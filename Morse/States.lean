module

public import Morse.Blocks
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic

/-!
# The states at boundaries of large substitution blocks

The common suffix controls images of transformations. The maps of the
three letters become permutations of one fixed set of states. A change of
initial state places the entire run, viewed at these boundaries, in this set.
-/

@[expose] public section

namespace Morse
open Letter Set

/-- After a finite transient every value in a finite alphabet recurs arbitrarily late. -/
theorem recurs {T : Type} [Finite T] (f : ℕ → T) :
    ∃ K, ∀ k ≥ K, ∀ b : ℕ, ∃ h ≥ b, f (k+h) = f k := by
  have aux (a : T) : ∃ N, ∀ k ≥ N, f k = a → ∀ n, ∃ i ≥ n, f i = a := by
    by_cases h : ∀ n, ∃ i ≥ n, f i = a
    · exact ⟨0,fun _ _ _ => h⟩
    push Not at h
    obtain ⟨n,hn⟩ := h
    exact ⟨n,fun k hk e => (hn k hk e).elim⟩
  choose N hn using aux
  obtain ⟨K,hK⟩ := Finite.exists_le N
  refine ⟨K,fun k hk b => ?_⟩
  obtain ⟨i,hi,e⟩ := hn (f k) k ((hK _).trans hk) rfl (k+b)
  exact ⟨i-k,by omega,by rwa [show k+(i-k)=i by omega]⟩

theorem stable {T : Type} [Finite T] (s : ℕ → Set T) (h : ∀ n, s (n+1) ⊆ s n) :
    ∃ K, ∀ k ≥ K, s k = s K := by
  obtain ⟨K,hK⟩ := recurs s
  have anti : Antitone s := antitone_nat_of_succ_le h
  refine ⟨K,fun k hk => Set.Subset.antisymm (anti hk) ?_⟩
  obtain ⟨m,hm,e⟩ := hK K le_rfl k
  exact e ▸ (show s (K+m) ⊆ s k from anti (by omega))

namespace Machine
variable {Q : Type} (M : Machine Q Letter Bool)

def act (k : ℕ) (a : Letter) : Q → Q := M.run (block k a)

theorem act_succ (k : ℕ) (a : Letter) (q : Q) :
    M.act (k+1) a q = M.act k (right a) (M.act k (left a) q) := by
  unfold act
  rw [block,run_append]

/-- All the letter transformations have the same range at large levels,
and restrict to bijections there. -/
structure Core (R : Set Q) (K : ℕ) : Prop where
  into : ∀ k ≥ K, ∀ a q, M.act k a q ∈ R
  perm : ∀ k ≥ K, ∀ a, BijOn (M.act k a) R R

theorem core [Finite Q] : ∃ (R : Set Q) (K : ℕ), M.Core R K := by
  let s := fun k => range (M.act k B)
  have fall (k) : s (k+1) ⊆ s k := by
    rintro _ ⟨q,rfl⟩
    exact ⟨M.act k C q,(M.act_succ k B q).symm⟩
  obtain ⟨l,hl⟩ := stable s fall
  let R := s l
  let K := l+2
  have into (k : ℕ) (hk : K ≤ k) (a : Letter) (q : Q) : M.act k a q ∈ R := by
    obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
    obtain ⟨w,hw⟩ := block_common d a
    change _ ∈ s l
    rw [← hl d (by unfold K at hk; omega)]
    unfold act
    rw [hw,run_append]
    exact ⟨_,rfl⟩
  have maps (k) (hk : K ≤ k) (a) : MapsTo (M.act k a) R R := fun q _ => into k hk a q
  have b (k) (hk : K ≤ k) : BijOn (M.act k B) R R := by
    apply ((Set.toFinite R).surjOn_iff_bijOn_of_mapsTo (maps k hk B)).mp
    intro x hx
    have hx' : x ∈ s (k+1) := by rw [hl _ (by unfold K at hk; omega)]; exact hx
    obtain ⟨y,hy⟩ := hx'
    exact ⟨M.act k C y,into k hk C y,(M.act_succ k B y).symm.trans hy⟩
  have prev (k) (hk : K ≤ k) (a : Letter) (next : BijOn (M.act (k+1) a) R R) :
      BijOn (M.act k (left a)) R R := by
    apply ((Set.toFinite R).injOn_iff_bijOn_of_mapsTo (maps k hk _)).mp
    intro x hx y hy e
    apply next.injOn hx hy
    rw [act_succ,act_succ,e]
  have c (k) (hk : K ≤ k) : BijOn (M.act k C) R R :=
    prev k hk B (b (k+1) (by omega))
  refine ⟨R,K,into,fun k hk a => ?_⟩
  cases a with
  | B => exact b k hk
  | C => exact c k hk
  | A => exact prev k hk C (c (k+1) (by omega))

variable {M} {R : Set Q} {K : ℕ}

/-- The state after j level-k blocks, beginning in q. -/
def travel (M : Machine Q Letter Bool) (k j : ℕ) (q : Q) : Q :=
  M.state u q (j*2^k)

theorem travel_zero (M : Machine Q Letter Bool) (k : ℕ) (q : Q) :
    M.travel k 0 q = q := by simp [travel,state]

theorem travel_succ (M : Machine Q Letter Bool) (k j : ℕ) (q : Q) :
    M.travel k (j+1) q = M.act k (u j) (M.travel k j q) := by
  unfold travel act
  rw [Nat.succ_mul,state_add,u_block]

theorem Core.rebase (h : M.Core R K) (q : Q) :
    ∃ p ∈ R, M.state u p (2^K) = M.state u q (2^K) := by
  obtain ⟨p,hp,e⟩ := (h.perm K le_rfl A).surjOn (h.into K le_rfl A q)
  rw [act,block_A] at e
  exact ⟨p,hp,e⟩

theorem Core.travel_perm (h : M.Core R K) {k : ℕ} (hk : K ≤ k) (j : ℕ) :
    BijOn (M.travel k j) R R := by
  induction j with
  | zero =>
    have : M.travel k 0 = id := funext (M.travel_zero k)
    rw [this]
    exact bijOn_id _
  | succ j ih =>
    have : M.travel k (j+1) = M.act k (u j) ∘ M.travel k j :=
      funext (M.travel_succ k j)
    rw [this]
    exact (h.perm k hk _).comp ih

end Machine
end Morse
