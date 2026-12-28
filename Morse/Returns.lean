module

public import Morse.States

/-!
# Odd returns and visits to every state and letter

At recurrent levels the maps induced by prefixes are closed under
composition. On a finite set of states any one of these maps that is
injective and preserves an orbit must be onto that orbit.
-/
@[expose] public section

namespace Morse
open Set Letter

/-- Finite observations always have representatives of bounded cost. -/
theorem representatives {X T : Type} [Finite T] (f : X → T) (cost : X → ℕ) :
    ∃ J, ∀ x, ∃ y, cost y ≤ J ∧ f y = f x := by
  have g (t : range f) : ∃ x, f x = t.val := t.property
  choose rep hr using g
  obtain ⟨J,hJ⟩ := Finite.exists_le (fun t => cost (rep t))
  exact ⟨J,fun x => ⟨rep ⟨f x,mem_range_self x⟩,hJ _,hr _⟩⟩

namespace Machine
variable {Q : Type} (M : Machine Q Letter Bool)

theorem travel_congr {k l : ℕ} (e : M.act k = M.act l) (j : ℕ) :
    M.travel k j = M.travel l j := by
  induction j with
  | zero => funext q; rw [travel_zero,travel_zero]
  | succ j ih => funext q; rw [travel_succ,travel_succ,e,ih]

theorem short_visits [Finite Q] : ∃ J, ∀ k i, ∃ j ≤ J,
    M.travel k j = M.travel k i ∧ u j = u i ∧ j%2 = i%2 := by
  let obs (r : ℕ × ℕ) := (M.act r.1, M.travel r.1 r.2, u r.2, (⟨r.2%2,by omega⟩ : Fin 2))
  obtain ⟨J,hJ⟩ := representatives obs Prod.snd
  refine ⟨J,fun k i => ?_⟩
  obtain ⟨⟨l,j⟩,hj,e⟩ := hJ (k,i)
  simp only [obs,Prod.mk.injEq,Fin.mk.injEq] at e
  exact ⟨j,hj,(M.travel_congr e.1.symm j).trans e.2.1,e.2.2⟩

theorem travel_join {k h i j : ℕ} (big : j+3 ≤ h) (e : M.act (k+h) = M.act k)
    (q : Q) : M.travel k (i*2^h+j) q = M.travel k j (M.travel k i q) := by
  have t := M.travel_congr e i
  have copy : chunk u (i*2^(k+h)) (j*2^k) = chunk u 0 (j*2^k) := by
    rw [show i*2^(k+h) = i*2^h*2^k by rw [pow_add]; ring,u_expand,prefix_expand,
      u_copy (by omega : j+2 ≤ h)]
  rw [← t]
  unfold travel
  rw [show (i*2^h+j)*2^k = i*2^(k+h)+j*2^k by rw [pow_add]; ring,state_add,copy]
  rfl

/-- The facts about the rebased run used in the counting argument. -/
structure Levels (p : Q) (P : Set Q) (K J : ℕ) : Prop where
  start : p ∈ P
  perm : ∀ k ≥ K, ∀ a, BijOn (M.act k a) P P
  visit : ∀ k ≥ K, ∀ q ∈ P, ∀ r ∈ P, ∀ a, ∃ i ≤ J, M.travel k i q = r ∧ u i = a
  back : ∀ k ≥ K, ∃ i ≤ J, i%2 = 1 ∧ M.travel k i p = p

theorem levels [Finite Q] (init : Q) :
    ∃ (p : Q) (P : Set Q) (K J t : ℕ), M.Levels p P K J ∧
      M.state u p t = M.state u init t := by
  obtain ⟨R,L,core⟩ := M.core
  obtain ⟨p,hp,meet⟩ := core.rebase init
  let orbit := fun k => range (fun i => M.travel k i p)
  have smaller (k) : orbit (k+1) ⊆ orbit k := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i*2,by simp only [travel, pow_succ', mul_assoc]⟩
  obtain ⟨D,hD⟩ := stable orbit smaller
  let P := orbit D
  obtain ⟨E,hE⟩ := recurs M.act
  obtain ⟨J,hJ⟩ := M.short_visits
  let K := L+D+E
  have toP (k) (hk : K ≤ k) (x : Q) : x ∈ P ↔ ∃ i, M.travel k i p = x := by
    change x ∈ orbit D ↔ x ∈ orbit k
    rw [hD k (by unfold K at hk; omega)]
  have liftP (k) (hk : K ≤ k) : P ⊆ R := by
    intro x hx
    obtain ⟨i,rfl⟩ := (toP k hk _).mp hx
    exact (core.travel_perm (k:=k) (by unfold K at hk; omega) i).mapsTo hp
  have join (k) (hk : K ≤ k) (i j) :
      ∃ m, (∀ y, M.travel k m y = M.travel k j (M.travel k i y)) ∧ u m = u j ∧ m%2 = j%2 := by
    obtain ⟨h,big,e⟩ := hE k (by unfold K at hk; omega) (j+3)
    refine ⟨i*2^h+j,fun y => M.travel_join big e y,u_copy_at big i,?_⟩
    obtain ⟨r,hr⟩ : 2 ∣ (2:ℕ)^h := dvd_pow_self 2 (by omega)
    rw [hr,show i*(2*r)+j = j+2*(i*r) by ring]
    omega
  have perm (k) (hk : K ≤ k) (j) : BijOn (M.travel k j) P P := by
    have maps : MapsTo (M.travel k j) P P := by
      intro x hx
      obtain ⟨i,rfl⟩ := (toP k hk _).mp hx
      obtain ⟨m,em,_⟩ := join k hk i j
      exact (toP k hk _).mpr ⟨m,em p⟩
    apply ((Set.toFinite P).injOn_iff_bijOn_of_mapsTo maps).mp
    exact (core.travel_perm (k:=k) (by unfold K at hk; omega) j).injOn.mono (liftP k hk)
  have hstart : p ∈ P := ⟨0,M.travel_zero D p⟩
  refine ⟨p,P,K,J,2^L,⟨hstart,?_,?_,?_⟩,meet⟩
  · intro k hk a
    obtain ⟨j,rfl⟩ := letter_occurs a
    have maps : MapsTo (M.act k (u j)) P P := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := (perm k hk j).surjOn hx
      rw [← travel_succ]
      exact (perm k hk (j+1)).mapsTo hy
    apply ((Set.toFinite P).injOn_iff_bijOn_of_mapsTo maps).mp
    exact (core.perm k (by unfold K at hk; omega) _).injOn.mono (liftP k hk)
  · intro k hk q hq r hr a
    obtain ⟨j,rfl⟩ := letter_occurs a
    obtain ⟨x,hx,ex⟩ := (perm k hk j).surjOn hr
    obtain ⟨s,es⟩ := (toP k hk _).mp hq
    let S := range (fun i => M.travel k i q)
    have sub : S ⊆ P := by
      rintro _ ⟨i,rfl⟩
      exact (perm k hk i).mapsTo hq
    have onS (v) : MapsTo (M.travel k v) S S := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨m,em,_⟩ := join k hk i v
      exact ⟨m,em q⟩
    have onto := ((Set.toFinite S).injOn_iff_bijOn_of_mapsTo (onS s)).mp
      ((perm k hk s).injOn.mono sub)
    obtain ⟨z,hz,ez⟩ := onto.surjOn (show q ∈ S from ⟨0,M.travel_zero k q⟩)
    have hpS : p ∈ S := ((perm k hk s).injOn (sub hz) hstart (ez.trans es.symm)) ▸ hz
    obtain ⟨v,rfl⟩ := (toP k hk _).mp hx
    obtain ⟨i,ei⟩ := onS v hpS
    change M.travel k i q = M.travel k v p at ei
    obtain ⟨l,el,ul,_⟩ := join k hk i j
    obtain ⟨n,hn,en,un,_⟩ := hJ k l
    exact ⟨n,hn,by rw [en,el,ei,ex],un.trans ul⟩
  · intro k hk
    obtain ⟨z,hz,ez⟩ := (perm k hk 1).surjOn hstart
    obtain ⟨i,rfl⟩ := (toP k hk _).mp hz
    obtain ⟨m,em,_,om⟩ := join k hk i 1
    obtain ⟨j,hj,ej,_,oj⟩ := hJ k m
    exact ⟨j,hj,oj.trans om,by rw [ej,em,ez]⟩

end Machine
end Morse
