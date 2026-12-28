module

public import Morse.Rigidity

/-!
# Output on both sides of a return

Two runs that merge after t letters have a fixed output displacement.
We compare the output on the first long block with a later copy and
then read one fixed symbol across the boundary of two shorter blocks.
-/
@[expose] public section

namespace Morse
open Letter Set

theorem front (l i : ℕ) :
    chunk u (i*2^(l+2)) (2^l) = block l A := by
  rw [show i*2^(l+2) = 2*(2*i)*2^l by rw [pow_add]; ring,
      u_block,u_even,u_even]
  cases u i <;> rfl

theorem back (l i : ℕ) :
    chunk u ((4*i+3)*2^l) (2^l) = block l B := by
  rw [show 4*i+3=2*(2*i+1)+1 by omega,u_block,u_odd,u_odd]
  cases u i <;> rfl

namespace Machine
variable {Q : Type} {M : Machine Q Letter Bool} {p init : Q} {P : Set Q}
variable {K J t L : ℕ}

theorem together (meet : M.state u p t = M.state u init t) {m : ℕ} (hm : t ≤ m) :
    M.state u p m = M.state u init m ∧
    M.count u init m + M.count u p t = M.count u p m + M.count u init t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [state_add,state_add,count_add,count_add,meet]
  exact ⟨rfl,by omega⟩

theorem rebased_live (meet : M.state u p t = M.state u init t)
    (live : ∀ b, ∃ n, b ≤ M.count u init n) :
    ∀ b, ∃ n, b ≤ M.count u p n := by
  intro b
  obtain ⟨n,hn⟩ := live (b+M.count u init t)
  have s := M.count_mono u init (by omega : n ≤ n+t)
  have e := (together meet (by omega : t ≤ n+t)).2
  exact ⟨n+t,by omega⟩

/-- After deleting the exceptional initial output, the two equal
input blocks give equal factors of the target word. -/
theorem return_align (meet : M.state u p t = M.state u init t) (run : M.Emits init u sigma)
    (n m v : ℕ) (hm : t ≤ m) (ret : M.state u p m = p)
    (copy : chunk u m v = chunk u 0 v)
    (long : M.count u p t + 2^(n+1) ≤ M.count u p v) :
    2^n ∣ M.count u p m := by
  obtain ⟨st,eq⟩ := together meet hm
  have full := run.interval m v
  rw [← st,ret,copy] at full
  have tv : t ≤ v := by
    by_contra! bad
    have := M.count_mono u p bad.le
    have : 0 < (2:ℕ)^(n+1) := Nat.pow_pos (by decide)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le tv
  have part := run.interval t r
  rw [← meet] at part
  rw [chunk_add, Nat.zero_add, out_append] at full
  change M.out (chunk u 0 t) p ++ M.out (chunk u t r) (M.state u p t) =
    chunk sigma (M.count u init m) _ at full
  rw [List.length_append,chunk_add] at full
  have tail := List.append_inj_right full (by simp)
  rw [part] at tail
  rw [count_add] at long
  apply aligned n (M.count u init t)
  intro j hj
  have w := (chunk_eq_iff ..).mp tail j (by omega)
  unfold sigma at w
  rw [show M.count u init m + (M.out (chunk u 0 t) p).length + j + 1 =
    M.count u init t + j + 1 + M.count u p m by
      change M.count u init m + M.count u p t + j + 1 = _
      omega] at w
  exact w

/-- At a fixed level L the output on the common suffix and prefix
is the same word for all sufficiently deep return boundaries. -/
theorem Levels.fixed (h : M.Levels p P K J) (meet : M.state u p t = M.state u init t)
    (run : M.Emits init u sigma) (hl : K ≤ L) (lt : t ≤ L)
    (long : ∀ q ∈ P, ∀ a, M.count u p t + M.count u init t + 2 ≤ M.size L q a) :
    ∃ c : Bool, ∀ r, M.state u p ((r+1)*2^(L+2)) = p →
      0 < M.count u p ((r+1)*2^(L+2)) ∧ pd (M.count u p ((r+1)*2^(L+2))) = c := by
  obtain ⟨q,hq,eq⟩ := (h.perm L hl B).surjOn h.start
  let x := M.out (block L B) q
  let y := M.out (block L A) p
  have xlong : M.count u p t + M.count u init t + 2 ≤ x.length := long q hq B
  have ylong : M.count u p t + M.count u init t + 2 ≤ y.length := long p h.start A
  let j := x.length + M.count u p t - (M.count u init t+1)
  have jlt : j < (x++y).length := by rw [List.length_append]; unfold j; omega
  refine ⟨(x++y)[j],fun r ret => ?_⟩
  let start := (4*r+3)*2^L
  let m := (r+1)*2^(L+2)
  have e : m = start+2^L := by unfold start m; rw [pow_add]; ring
  have lo : t ≤ start := by
    have w : L < 2^L := Nat.lt_two_pow_self
    exact lt.trans (w.le.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*r+3)))
  have pos : M.state u p start ∈ P := h.travel_mem hl p h.start (4*r+3)
  have ret' : M.state u p m = p := ret
  have first : chunk u start (2^L) = block L B := Morse.back L r
  have prev : M.state u p start = q := by
    apply (h.perm L hl B).injOn pos hq
    rw [eq]
    rw [e,state_add,first] at ret'
    exact ret'
  obtain ⟨s,re⟩ := together meet lo
  have len : M.count u p m = M.count u p start + x.length := by
    rw [e,count_add,first,prev]
  have both := run.interval start (2^L+2^L)
  have next : chunk u (start+2^L) (2^L) = block L A := by rw [← e]; exact front L (r+1)
  rw [← s,prev,chunk_add,first,next,out_append,show M.run (block L B) q = p from eq] at both
  change x++y = chunk sigma (M.count u init start) (x++y).length at both
  have d : M.count u init start + j + 1 = M.count u p m := by unfold j; omega
  have b := List.getElem_of_eq both jlt
  rw [chunk_get _ _ _ _ jlt,sigma,d] at b
  exact ⟨by change 0 < M.count u p m; omega,b.symm⟩

/-- No finite-state machine recovers period doubling on the paired input. -/
theorem impossible [Finite Q] (run : M.Emits init u sigma) : False := by
  obtain ⟨p,P,K,J,t,h,meet⟩ := M.levels init
  let a := M.count u p t
  let b := M.count u init t
  obtain ⟨D,hd,grow⟩ := h.grow (rebased_live meet run.live) (a+b+2)
  let L := D+t
  have big (n) (q) (hq : q ∈ P) (z) :
      2^n*(a+b+2) ≤ M.size (L+n) q z := by
    have w := grow (t+n) q hq z
    rw [← Nat.add_assoc] at w
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show n ≤ t+n by omega))) w
  have hl : K ≤ L := by unfold L; omega
  have lt : t ≤ L := by unfold L; omega
  obtain ⟨c,hc⟩ := h.fixed meet run hl lt (by simpa [a,b] using big 0)
  apply h.incompatible (s:=L+2) (by omega) c
  intro n i hi ret
  let m := i*2^(L+2+n)
  have mid : M.state u p m = p := ret
  obtain ⟨r,hr⟩ : ∃ r, m = (r+1)*2^(L+2) := by
    have pos : 0 < i*2^n := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    refine ⟨i*2^n-1,?_⟩
    unfold m
    rw [Nat.sub_add_cancel pos,pow_add]
    ring
  have point : 0 < M.count u p m ∧ pd (M.count u p m) = c := by
    rw [hr] at mid ⊢
    exact hc r mid
  refine ⟨point.1,?_,point.2⟩
  have tl : t ≤ m := by
    rw [hr]
    exact (show t ≤ L+2 by omega).trans (Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)))
  apply return_align meet run n m (2^(L+n)) tl mid
  · unfold m
    rw [show L+2+n=L+n+2 by omega,front,block_A]
  · have w := big n p h.start A
    unfold size at w
    rw [block_A] at w
    change 2^n*(a+b+2) ≤ M.count u p (2^(L+n)) at w
    rw [pow_succ]
    apply le_trans _ w
    rw [Nat.mul_add]
    exact Nat.add_le_add ((Nat.le_add_right a b).trans (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (by decide)))) le_rfl

end Machine
end Morse
