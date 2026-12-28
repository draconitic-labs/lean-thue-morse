module

public import Mathlib.Data.List.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Tactic.Ring

/-!
# Finite-state transducers on streams

A transition reads a single input letter and emits an arbitrary list. The
output on a stream must have unbounded length. No bound on the delay
between output symbols is assumed.
-/

@[expose] public section

namespace Morse

variable {α β γ Q R : Type}

/-- The half-open interval of length n starting at i in a stream. -/
def chunk (x : ℕ → α) (i : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => x i :: chunk x (i+1) n

@[simp] theorem chunk_zero (x : ℕ → α) (i : ℕ) : chunk x i 0 = [] := rfl

@[simp] theorem chunk_one (x : ℕ → α) (i : ℕ) : chunk x i 1 = [x i] := rfl

@[simp] theorem chunk_length (x : ℕ → α) (i n : ℕ) : (chunk x i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [chunk,ih]

theorem chunk_add (x : ℕ → α) (i m n : ℕ) :
    chunk x i (m+n) = chunk x i m ++ chunk x (i+m) n := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,chunk,chunk,ih,List.cons_append,
        show i+1+m=i+(m+1) by omega]

theorem chunk_last (x : ℕ → α) (i n : ℕ) :
    chunk x i (n+1) = chunk x i n ++ [x (i+n)] := chunk_add x i n 1

theorem chunk_get (x : ℕ → α) (i n j : ℕ) (h : j < n) :
    (chunk x i n)[j]'(by simpa) = x (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [chunk]
    | succ j =>
      simpa [chunk, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (i+1) j (by omega)

theorem chunk_eq_iff (x y : ℕ → α) (i j n : ℕ) :
    chunk x i n = chunk y j n ↔ ∀ k < n, x (i+k) = y (j+k) := by
  constructor
  · intro e k hk
    rw [← chunk_get x i n k hk,← chunk_get y j n k hk]
    exact List.getElem_of_eq e _
  · intro h
    apply List.ext_getElem (by simp)
    intro k hk _
    have u : k < n := by simpa using hk
    rw [chunk_get _ _ _ _ u,chunk_get _ _ _ _ u]
    exact h k (by simpa using hk)

/-- A deterministic sequential finite-state machine when Q is finite. -/
structure Machine (Q α β : Type) where
  step : Q → α → Q
  write : Q → α → List β

namespace Machine
variable (M : Machine Q α β)

def run : List α → Q → Q
  | [],q => q
  | a::w,q => run w (M.step q a)

def out : List α → Q → List β
  | [],_ => []
  | a::w,q => M.write q a ++ out w (M.step q a)

@[simp] theorem run_nil (q : Q) : M.run [] q = q := rfl
@[simp] theorem out_nil (q : Q) : M.out [] q = [] := rfl
@[simp] theorem run_single (a : α) (q : Q) : M.run [a] q = M.step q a := rfl
@[simp] theorem out_single (a : α) (q : Q) : M.out [a] q = M.write q a := by simp [out]

theorem run_append (v w : List α) (q : Q) :
    M.run (v++w) q = M.run w (M.run v q) := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih => exact ih (M.step q a)

theorem out_append (v w : List α) (q : Q) :
    M.out (v++w) q = M.out v q ++ M.out w (M.run v q) := by
  induction v generalizing q with
  | nil => simp
  | cons a v ih => simp only [List.cons_append,out,run,ih,List.append_assoc]

/-- State after reading n letters. -/
def state (x : ℕ → α) (q : Q) (n : ℕ) := M.run (chunk x 0 n) q

/-- Number of output letters after reading n letters. -/
def count (x : ℕ → α) (q : Q) (n : ℕ) := (M.out (chunk x 0 n) q).length

theorem state_add (x : ℕ → α) (q : Q) (i n : ℕ) :
    M.state x q (i+n) = M.run (chunk x i n) (M.state x q i) := by
  unfold state
  rw [chunk_add,Nat.zero_add,run_append]

theorem count_add (x : ℕ → α) (q : Q) (i n : ℕ) :
    M.count x q (i+n) = M.count x q i + (M.out (chunk x i n) (M.state x q i)).length := by
  unfold count state
  rw [chunk_add,Nat.zero_add,out_append,List.length_append]

theorem count_mono (x : ℕ → α) (q : Q) : Monotone (M.count x q) := by
  intro i j h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_add]
  exact Nat.le_add_right _ _

/-- All finite output words agree with the target and have unbounded length. -/
structure Emits (q : Q) (x : ℕ → α) (y : ℕ → β) : Prop where
  agree : ∀ n, M.out (chunk x 0 n) q = chunk y 0 (M.count x q n)
  live : ∀ b : ℕ, ∃ n, b ≤ M.count x q n

variable {M} {q : Q} {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}

theorem Emits.interval (h : M.Emits q x y) (i n : ℕ) :
    M.out (chunk x i n) (M.state x q i) =
      chunk y (M.count x q i) (M.out (chunk x i n) (M.state x q i)).length := by
  have e := h.agree (i+n)
  rw [chunk_add,Nat.zero_add,out_append,h.agree i,count_add,chunk_add,Nat.zero_add] at e
  exact List.append_cancel_left e

/-- Feed the entire output of each transition to the next machine. -/
def cascade (M : Machine Q α β) (N : Machine R β γ) : Machine (Q × R) α γ where
  step p a := (M.step p.1 a, N.run (M.write p.1 a) p.2)
  write p a := N.out (M.write p.1 a) p.2

theorem out_cascade (M : Machine Q α β) (N : Machine R β γ) (w : List α) (q : Q) (r : R) :
    (M.cascade N).out w (q,r) = N.out (M.out w q) r := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih =>
    simp only [out,cascade,out_append]
    exact congrArg (N.out (M.write q a) r ++ ·) (ih (M.step q a) (N.run (M.write q a) r))

theorem Emits.cascade {N : Machine R β γ} {r : R}
    (h : M.Emits q x y) (g : N.Emits r y z) :
    (M.cascade N).Emits (q,r) x z := by
  have eq (i) : (M.cascade N).count x (q,r) i = N.count y r (M.count x q i) := by
    unfold count
    rw [out_cascade,h.agree,chunk_length]
  constructor
  · intro i
    rw [eq,out_cascade,h.agree,g.agree]
  · intro b
    obtain ⟨m,hm⟩ := g.live b
    obtain ⟨n,hn⟩ := h.live m
    exact ⟨n,by rw [eq]; exact hm.trans (N.count_mono y r hn)⟩

end Machine

/-- Output by a deterministic transducer with an arbitrary finite state set. -/
def Transduces (x : ℕ → α) (y : ℕ → β) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : Machine Q α β) (q : Q), M.Emits q x y

theorem Transduces.trans {x : ℕ → α} {y : ℕ → β} {z : ℕ → γ}
    (f : Transduces x y) (g : Transduces y z) : Transduces x z := by
  obtain ⟨Q,hQ,M,q,h⟩ := f
  obtain ⟨R,hR,N,r,k⟩ := g
  exact ⟨Q × R, inferInstance, M.cascade N, (q,r), h.cascade k⟩

def UltimatelyPeriodic (x : ℕ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ b : ℕ, ∀ n ≥ b, x (n+p) = x n

def PrimeWord (x : ℕ → Bool) : Prop :=
  ∀ y : ℕ → Bool, Transduces x y → UltimatelyPeriodic y ∨ Transduces y x

end Morse
