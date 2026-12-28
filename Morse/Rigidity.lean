module

public import Morse.Lengths

/-!
# A finite alignment argument

Normalized output lengths at short returns have bounded denominators.
Once the length bounds are close enough, two consecutive levels force
an exact ratio. Using odd return times makes the output symbols alternate.
-/
@[expose] public section

namespace Morse
open Letter Set

private theorem bern (x r : ℕ) :
    (r+x)*x^r ≤ x*(x+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = ((r+1+x)*x)*x^r := by ring
      _ ≤ ((r+x)*(x+1))*x^r := Nat.mul_le_mul_right _ (by
        rw [show (r+x)*(x+1) = (r+1+x)*x+r by ring]
        omega)
      _ = (r+x)*x^r*(x+1) := by ring
      _ ≤ x*(x+1)^r*(x+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem squeeze (x D : ℕ) (hx : 0 < x) :
    ∃ r, D*x^r < (x+1)^r := by
  let r := x*D+1
  refine ⟨r,Nat.lt_of_mul_lt_mul_left (a := x) ?_⟩
  rw [← Nat.mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by unfold r; omega)
    (Nat.pow_pos hx)) (bern x r)

private theorem gap {a b m : ℕ} (u : m ∣ a) (v : m ∣ b) (h : a < b+m) : a ≤ b := by
  by_contra! e
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt e) (Nat.dvd_sub u v)
  omega

private theorem rigid {j g x y l w n J : ℕ} (hj : j ≤ J) (hg : g ≤ J)
    (small : J*J*w < 2^n) (u : 2^n ∣ x) (v : 2^(n+1) ∣ y)
    (a : j*l ≤ x ∧ x ≤ j*(l+w)) (b : g*(2*l) ≤ y ∧ y ≤ g*(2*l+2*w)) :
    2*(x*g) = y*j := by
  have d : 2^(n+1) ∣ 2*(x*g) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left u _)
  have e : 2^(n+1) ∣ y*j := dvd_mul_of_dvd_left v _
  have c : 2*(j*g*w) < 2^(n+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hg)).trans_lt small) (by decide)
  have a₁ : 2*(j*g*l) ≤ 2*(x*g) := by
    rw [show j*g*l = j*l*g by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.1)
  have a₂ : 2*(x*g) ≤ 2*(j*g*l)+2*(j*g*w) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g a.2)).trans_eq (by ring)
  have b₁ : 2*(j*g*l) ≤ y*j := by
    rw [show 2*(j*g*l) = g*(2*l)*j by ring]
    exact Nat.mul_le_mul_right _ b.1
  have b₂ : y*j ≤ 2*(j*g*l)+2*(j*g*w) :=
    (Nat.mul_le_mul_right _ b.2).trans_eq (by ring)
  exact Nat.le_antisymm (gap d e (by omega)) (gap e d (by omega))

namespace Machine.Levels
variable {Q : Type} [Finite Q] {M : Machine Q Letter Bool}
variable {p : Q} {P : Set Q} {K J s : ℕ} (h : M.Levels p P K J)
include h

theorem fine (hs : K ≤ s) :
    ∃ n l w, M.Bound P (s+n) l w ∧ J*J*w < 2^n := by
  obtain ⟨d,hd⟩ := M.wide P s
  let b := J+3
  let x := 2^b-1
  have ex : x+1 = 2^b := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have xp : 0 < x := by
    have t := Nat.lt_two_pow_self (n := b)
    unfold b at *
    omega
  have aux (r : ℕ) : ∃ l, M.Bound P (s+b*r) l (x^r*d) := by
    induction r with
    | zero => simpa using (show ∃ l, M.Bound P s l d from ⟨_,hd⟩)
    | succ r ih =>
      obtain ⟨l,hl⟩ := ih
      rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',Nat.mul_assoc]
      exact ⟨_,h.narrow (by omega) hl⟩
  obtain ⟨r,hr⟩ := squeeze x (J*J*d) xp
  obtain ⟨l,hl⟩ := aux r
  refine ⟨b*r,l,_,hl,?_⟩
  rw [pow_mul,← ex,show J*J*(x^r*d) = J*J*d*x^r by ring]
  exact hr

/-- The same output symbol cannot occur at all these aligned return positions. -/
theorem incompatible (hs : K ≤ s) (letter : Bool)
    (observe : ∀ n i, i%2 = 1 → M.travel (s+n) i p = p →
      let d := M.count u p (i*2^(s+n))
      0 < d ∧ 2^n ∣ d ∧ pd d = letter) : False := by
  obtain ⟨n,l,w,b,small⟩ := h.fine hs
  obtain ⟨j,hj,oj,hj'⟩ := h.back (s+n) (by omega)
  obtain ⟨g,hg,og,hg'⟩ := h.back (s+(n+1)) (by omega)
  obtain ⟨px,dx,ex⟩ := observe n j oj hj'
  obtain ⟨_,dy,ey⟩ := observe (n+1) g og hg'
  have b' := h.double (k:=s+n) (by omega) b
  rw [Nat.add_assoc] at b'
  have rel := rigid hj hg small dx dy
    (h.count_bound (by omega) b j) (h.count_bound (by omega) b' g)
  have z := congrArg pd rel
  rw [pd_double (Nat.mul_pos px (by omega)),pd_mul_odd _ g og,pd_mul_odd _ j oj,ex,ey] at z
  cases letter <;> contradiction

end Machine.Levels
end Morse
