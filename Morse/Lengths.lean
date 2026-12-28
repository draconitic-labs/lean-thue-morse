module

public import Morse.Returns

/-!
# Uniform control of the output length

If lengths at a given level lie in an interval of width w, the next b
levels give width at most (2^b - 1) w. Here b is fixed and all the larger
blocks contain a common output contribution. We use integer bounds only.
-/
@[expose] public section

namespace Morse.Machine
open Letter Set

variable {Q : Type} {M : Machine Q Letter Bool}
variable {p : Q} {P : Set Q} {K J k l w : ℕ}

def size (M : Machine Q Letter Bool) (k : ℕ) (q : Q) (a : Letter) :=
  (M.out (block k a) q).length

def Bound (M : Machine Q Letter Bool) (P : Set Q) (k l w : ℕ) : Prop :=
  ∀ q ∈ P, ∀ a : Letter, l ≤ M.size k q a ∧ M.size k q a ≤ l+w

theorem wide [Finite Q] (M : Machine Q Letter Bool) (P : Set Q) (k : ℕ) :
    ∃ w, M.Bound P k 0 w := by
  obtain ⟨w,hw⟩ := Finite.exists_le (fun z : Q × Letter => M.size k z.1 z.2)
  exact ⟨w,fun q _ a => ⟨Nat.zero_le _,by rw [zero_add]; exact hw (q,a)⟩⟩

namespace Levels
variable (h : M.Levels p P K J)
include h

theorem run_mem (hk : K ≤ k) (q : Q) (hq : q ∈ P) (v : List Letter) :
    M.run (expand k v) q ∈ P := by
  induction v generalizing q with
  | nil => exact hq
  | cons a v ih =>
    change M.run (block k a ++ expand k v) q ∈ P
    rw [run_append]
    exact ih _ ((h.perm k hk a).mapsTo hq)

theorem travel_mem (hk : K ≤ k) (q : Q) (hq : q ∈ P) (i : ℕ) :
    M.travel k i q ∈ P := by
  unfold travel state
  rw [prefix_expand]
  exact h.run_mem hk q hq _

theorem total (hk : K ≤ k) (b : M.Bound P k l w) (q : Q) (hq : q ∈ P)
    (v : List Letter) :
    v.length*l ≤ (M.out (expand k v) q).length ∧
      (M.out (expand k v) q).length ≤ v.length*(l+w) := by
  induction v generalizing q with
  | nil => simp
  | cons a v ih =>
    have s := b q hq a
    unfold size at s
    have t := ih _ ((h.perm k hk a).mapsTo hq)
    unfold act at t
    rw [show expand k (a::v) = block k a ++ expand k v from rfl,out_append,
      List.length_append,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem count_bound (hk : K ≤ k) (b : M.Bound P k l w) (i : ℕ) :
    i*l ≤ M.count u p (i*2^k) ∧ M.count u p (i*2^k) ≤ i*(l+w) := by
  unfold count
  rw [prefix_expand]
  simpa only [chunk_length] using h.total hk b p h.start (chunk u 0 i)

theorem double (hk : K ≤ k) (b : M.Bound P k l w) :
    M.Bound P (k+1) (2*l) (2*w) := by
  intro q hq a
  unfold size
  rw [block_add]
  have t := h.total hk b q hq (block 1 a)
  rw [block_length,pow_one,Nat.mul_add] at t
  exact t

/-- A visit to the fixed state p and letter A near the beginning of every block. -/
theorem shared (hk : K ≤ k) (q : Q) (hq : q ∈ P) (a : Letter) :
    ∃ v z, block (J+3) a = v ++ [A] ++ z ∧ M.run (expand k v) q = p := by
  obtain ⟨i,hi,hit,e⟩ := h.visit k hk q hq p h.start A
  obtain ⟨z,hz⟩ := common_prefix (h := J+3) (j:=i+1) (by omega) a
  refine ⟨chunk u 0 i,z,?_,?_⟩
  · rwa [chunk_last,Nat.zero_add,e] at hz
  · unfold travel state at hit
    rwa [prefix_expand] at hit

theorem narrow (hk : K ≤ k) (b : M.Bound P k l w) :
    M.Bound P (k+(J+3)) ((2^(J+3)-1)*l + M.size k p A) ((2^(J+3)-1)*w) := by
  intro q hq a
  obtain ⟨v,z,e,hit⟩ := h.shared hk q hq a
  have sum : 2^(J+3)-1 = v.length+z.length := by
    have hl := block_length (J+3) a
    rw [e,List.length_append,List.length_append,List.length_singleton] at hl
    omega
  have t := h.total hk b q hq v
  have r := h.total hk b (M.run (block k A) p) ((h.perm k hk A).mapsTo h.start) z
  rw [Nat.mul_add] at t r
  unfold size
  rw [block_add,e,expand_append,expand_append,expand_single,out_append,run_append,
      out_append,hit,List.length_append,List.length_append,sum,Nat.add_mul,Nat.add_mul]
  omega

variable [Finite Q]

/-- Even a machine with erasing transitions emits arbitrarily many letters
on all high-level blocks, provided it emits an infinite stream on this input. -/
theorem grow (live : ∀ d, ∃ i, d ≤ M.count u p i) (d : ℕ) :
    ∃ L ≥ K, ∀ n, ∀ q ∈ P, ∀ a, 2^n*d ≤ M.size (L+n) q a := by
  obtain ⟨i,hi⟩ := live d
  let k := K+i
  have hk : K ≤ k := by unfold k; omega
  have big : d ≤ M.size k p A := by
    unfold size
    rw [block_A]
    exact hi.trans (M.count_mono u p (le_trans (show i ≤ k by unfold k; omega)
      Nat.lt_two_pow_self.le))
  obtain ⟨w,hw⟩ := M.wide P k
  have one := h.narrow hk hw
  let L := k+(J+3)
  have hL : K ≤ L := by unfold L; omega
  refine ⟨L,hL,?_⟩
  intro n
  induction n with
  | zero =>
    intro q hq a
    have x := (one q hq a).1
    rw [pow_zero,one_mul]
    exact big.trans ((Nat.le_add_left _ _).trans x)
  | succ n ih =>
    intro q hq a
    have x := ih q hq (left a)
    have y := ih _ ((h.perm (L+n) (by omega) (left a)).mapsTo hq) (right a)
    unfold size at x y ⊢
    unfold act at y
    rw [← Nat.add_assoc,block,out_append,List.length_append,pow_succ',Nat.mul_assoc]
    omega

end Levels
end Morse.Machine
