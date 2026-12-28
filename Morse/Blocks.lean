module

public import Morse.Words

/-!
# The length-two substitution

At level `k`, every aligned block of length `2^k` is determined by
one letter of the input. Two further levels give a common first and last block.
-/
@[expose] public section

namespace Morse

open Letter

def block : ℕ → Letter → List Letter
  | 0,a => [a]
  | k+1,a => block k (left a) ++ block k (right a)

def expand (k : ℕ) (w : List Letter) := w.flatMap (block k)

@[simp] theorem expand_nil (k : ℕ) : expand k [] = [] := rfl
@[simp] theorem expand_single (k : ℕ) (a : Letter) :
    expand k [a] = block k a := by simp [expand]

theorem expand_append (k : ℕ) (x y : List Letter) :
    expand k (x++y) = expand k x ++ expand k y := List.flatMap_append

@[simp] theorem block_length (k : ℕ) (a : Letter) : (block k a).length = 2^k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [block,List.length_append,ih,ih,pow_succ]; omega

@[simp] theorem expand_length (k : ℕ) (w : List Letter) :
    (expand k w).length = w.length * 2^k := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change (block k a ++ expand k w).length = _
    rw [List.length_append,block_length,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

theorem block_add (k r : ℕ) (a : Letter) :
    block (k+r) a = expand k (block r a) := by
  induction r generalizing a with
  | zero => simp [block]
  | succ r ih =>
    rw [← Nat.add_assoc,block,ih,ih,show block (r+1) a =
      block r (left a) ++ block r (right a) from rfl,expand_append]

theorem u_zero : u 0 = A := by decide +kernel

theorem letter_occurs (a : Letter) : ∃ j, u j = a := by
  cases a with
  | A => exact ⟨0,u_zero⟩
  | B => exact ⟨3,by decide +kernel⟩
  | C => exact ⟨1,by decide +kernel⟩

theorem u_block (k n : ℕ) :
    chunk u (n*2^k) (2^k) = block k (u n) := by
  induction k generalizing n with
  | zero => simp [block]
  | succ k ih =>
    rw [show 2^(k+1)=2^k+2^k by rw [pow_succ]; omega,chunk_add,
        show n*(2^k+2^k) = 2*n*2^k by ring,
        show 2*n*2^k+2^k=(2*n+1)*2^k by ring,ih,ih,u_even,u_odd]
    rfl

theorem u_expand (k n j : ℕ) :
    chunk u (n*2^k) (j*2^k) = expand k (chunk u n j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,add_comm (j*_),chunk_add,u_block,
        show n*2^k + 2^k = (n+1)*2^k by ring,ih]
    rfl

theorem prefix_expand (k j : ℕ) :
    chunk u 0 (j*2^k) = expand k (chunk u 0 j) := by
  simpa using u_expand k 0 j

theorem block_A (k : ℕ) : block k A = chunk u 0 (2^k) := by
  simpa [u_zero] using (u_block k 0).symm

theorem block_common (k : ℕ) (a : Letter) :
    ∃ z, block (k+2) a = block k A ++ z ++ block k B := by
  refine ⟨block k (right (left a)) ++ block k (left (right a)),?_⟩
  have l : left (left a) = A := by cases a <;> rfl
  have r : right (right a) = B := by cases a <;> rfl
  simp only [block,l,r,List.append_assoc]

theorem common_prefix {h j : ℕ} (big : j+2 ≤ h) (a : Letter) :
    ∃ w, block h a = chunk u 0 j ++ w := by
  obtain ⟨k,hk⟩ : ∃ k, h = k+2 := ⟨h-2,by omega⟩
  subst h
  obtain ⟨v,hv⟩ := block_common k a
  have low : j ≤ 2^k := le_trans (show j ≤ k by omega) (Nat.lt_two_pow_self.le)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le low
  rw [hv,block_A,hr,chunk_add,Nat.zero_add,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

theorem u_copy {h j : ℕ} (big : j+2 ≤ h) (i : ℕ) :
    chunk u (i*2^h) j = chunk u 0 j := by
  obtain ⟨w,hw⟩ := common_prefix big (u i)
  have e := (u_block h i).trans hw
  have low : j ≤ 2^h := le_trans (show j ≤ h by omega) Nat.lt_two_pow_self.le
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le low
  have u' : chunk u (i*2^h) (j+r) = chunk u 0 j ++ w := by rw [← hr]; exact e
  rw [chunk_add] at u'
  exact (List.append_inj u' (by simp)).1

theorem u_copy_at {h j : ℕ} (big : j+3 ≤ h) (i : ℕ) : u (i*2^h+j) = u j := by
  have e := (chunk_eq_iff ..).mp (u_copy (j := j+1) (h := h) big i) j (by omega)
  simpa using e

end Morse
