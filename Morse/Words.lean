module

public import Morse.Streams
public import Mathlib.Data.Fintype.Basic

/-!
# The period-doubling word and its two-in-three subsequence

The auxiliary function `pd` uses positive positions. All streams use zero-based indices.
-/
@[expose] public section

namespace Morse

def pd (n : ℕ) : Bool :=
  if n = 0 then false else if n % 2 = 1 then true else !(pd (n/2))
termination_by n

theorem pd_double {n : ℕ} (hn : 0 < n) : pd (2*n) = !pd n := by
  rw [pd, ite_eq_right (by omega), ite_eq_right (by omega), show 2*n/2 = n by omega]

theorem pd_odd {n : ℕ} (h : n % 2 = 1) : pd n = true := by
  rw [pd, ite_eq_right (by omega), ite_eq_left h]

theorem pd_two {n : ℕ} (h : n % 4 = 2) : pd n = false := by
  rw [pd, ite_eq_right (by omega), ite_eq_right (by omega), pd_odd (by omega)]
  rfl

theorem pd_mul_odd (n j : ℕ) (hj : j % 2 = 1) : pd (n*j) = pd n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases nz : n = 0
    · simp [nz]
    by_cases he : n % 2 = 1
    · rw [pd_odd he, pd_odd (by rw [Nat.mul_mod,he,hj])]
    have h : n = 2*(n/2) := by omega
    have h' : 0 < n/2 := by omega
    calc
      pd (n*j) = pd (2*(n/2*j)) := by congr 1; rw [← mul_assoc, ← h]
      _ = !pd (n/2) := by
        rw [pd_double (Nat.mul_pos h' (by omega)), ih _ (by omega)]
      _ = pd n := by rw [← pd_double h', ← h]

def sigma (n : ℕ) := pd (n+1)
def tau (n : ℕ) := sigma (3*(n/2) + n%2)

theorem tau_even (n : ℕ) : tau (2*n) = sigma (3*n) := by
  unfold tau
  congr 1
  omega

theorem tau_odd (n : ℕ) : tau (2*n+1) = sigma (3*n+1) := by
  unfold tau
  congr 1
  omega

/-- Equal factors of length 2^(m+1) have starting positions equal modulo 2^m. -/
theorem aligned (m i d : ℕ)
    (h : ∀ j < 2^(m+1), pd (i+j+1) = pd (i+j+1+d)) : 2^m ∣ d := by
  induction m generalizing i d with
  | zero => simp
  | succ m ih =>
    have b : 4 ≤ 2^(m+1+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m+1+1 by omega)
    have even : 2 ∣ d := by
      by_contra bad
      have e := h ((5-i%4)%4) (by omega)
      rw [pd_two (by omega),pd_odd (by omega)] at e
      contradiction
    obtain ⟨r,rfl⟩ := even
    rw [Nat.pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)]
    apply ih (i/2)
    intro j hj
    have h' := h (2*(i/2+j+1)-(i+1)) (by rw [pow_succ]; omega)
    rw [show i+(2*(i/2+j+1)-(i+1))+1 = 2*(i/2+j+1) by omega,
        ← Nat.mul_add,pd_double (by omega),pd_double (by omega)] at h'
    simpa using h'

private theorem no_period (p : ℕ) (hp : 0 < p) (a b : ℕ)
    (h : ∀ n ≥ b, pd (3*(n+p)+a) = pd (3*n+a)) : False := by
  induction p using Nat.strong_induction_on generalizing a b with
  | _ p ih =>
    by_cases he : 2 ∣ p
    · obtain ⟨r,rfl⟩ := he
      let e := a%2
      apply ih r (by omega) (by omega) ((3*e+a)/2) (b+1)
      intro n hn
      have v := h (2*n+e) (by omega)
      have w : e = a%2 := rfl
      rw [show 3*(2*n+e+2*r)+a = 2*(3*(n+r)+(3*e+a)/2) by omega,
          show 3*(2*n+e)+a = 2*(3*n+(3*e+a)/2) by omega,
          pd_double (by omega),pd_double (by omega)] at v
      simpa using v
    have e := h (4*b+(a+2)%4) (by omega)
    rw [pd_odd (by omega),pd_two (by omega)] at e
    contradiction

theorem tau_aperiodic : ¬ UltimatelyPeriodic tau := by
  rintro ⟨p,hp,b,h⟩
  apply no_period p hp 1 b
  intro n hn
  have e : tau (2*(n+p)) = tau (2*n) := by
    rw [show 2*(n+p) = 2*n+p+p by omega,h _ (by omega),h _ (by omega)]
  rw [tau_even,tau_even] at e
  exact e

/-- Start at 0 and toggle where consecutive binary digit sums have different parity. -/
def thue : ℕ → Bool
  | 0 => false
  | n+1 => xor (thue n) (sigma n)

/-- The usual pair substitution for Thue--Morse. -/
theorem thue_pair (n : ℕ) :
    thue (2*n) = thue n ∧ thue (2*n+1) = !thue n := by
  have odd (i : ℕ) : thue (2*i+1) = !thue (2*i) := by
    rw [thue,sigma,pd_odd (by omega)]
    cases thue (2*i) <;> rfl
  suffices e : thue (2*n) = thue n by exact ⟨e,by rw [odd,e]⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,thue,odd,ih,thue]
    change xor (!thue n) (pd (2*(n+1))) = xor (thue n) (pd (n+1))
    rw [pd_double (by omega)]
    cases thue n <;> cases pd (n+1) <;> rfl

inductive Letter | A | B | C deriving DecidableEq
open Letter
instance : Fintype Letter := ⟨{A,B,C},by intro a; cases a <;> simp⟩

def pair : Letter → List Bool
  | A => [true,false]
  | B => [false,true]
  | C => [true,true]

def u (n : ℕ) : Letter :=
  if !sigma (3*n) then B else if !sigma (3*n+1) then A else C

def left : Letter → Letter | B => C | _ => A
def right : Letter → Letter | A => C | _ => B

theorem pairs (n : ℕ) : chunk tau (2*n) 2 = pair (u n) := by
  change [tau (2*n),tau (2*n+1)] = _
  rw [tau_even,tau_odd]
  have one : sigma (3*n) = true ∨ sigma (3*n+1) = true := by
    by_cases e : (3*n+1)%2 = 1
    · exact Or.inl (pd_odd e)
    exact Or.inr (pd_odd (by omega))
  unfold u
  cases e : sigma (3*n) <;> cases f : sigma (3*n+1) <;> simp_all [pair]

theorem u_even (n : ℕ) : u (2*n) = left (u n) := by
  have a : sigma (3*(2*n)) = true := pd_odd (by omega)
  have b : sigma (3*(2*n)+1) = !sigma (3*n) := by
    unfold sigma
    rw [show 3*(2*n)+1+1=2*(3*n+1) by omega,pd_double (by omega)]
  unfold u
  rw [a,b]
  cases sigma (3*n) <;> cases sigma (3*n+1) <;> rfl

theorem u_odd (n : ℕ) : u (2*n+1) = right (u n) := by
  have a : sigma (3*(2*n+1)) = !sigma (3*n+1) := by
    unfold sigma
    rw [show 3*(2*n+1)+1=2*(3*n+1+1) by omega,pd_double (by omega)]
  have b : sigma (3*(2*n+1)+1) = true := pd_odd (by omega)
  have one : sigma (3*n) = true ∨ sigma (3*n+1) = true := by
    by_cases e : (3*n+1)%2 = 1
    · exact Or.inl (pd_odd e)
    exact Or.inr (pd_odd (by omega))
  unfold u
  rw [a,b]
  cases e : sigma (3*n) <;> cases f : sigma (3*n+1) <;> simp_all [right]

end Morse
