module

public import Morse.Alignment
public import Mathlib.Data.Fintype.Option

/-!
# A strict finite-state transduct of Thue--Morse

The binary sequence `tau` retains the first two letters of each triple of
the period-doubling sequence `sigma`. This example was proposed in question
18 of Endrullis, Klop, Saarela and Whiteland, *Degrees of Transducibility*
(2015). It gives negative answers to their questions 17 and 18 and to
problem 11 in Jeffrey Shallit's 2014 BCTCS talk.
-/

@[expose] public section

namespace Morse
open Letter

theorem Machine.emits_of_prefixes {Q α β : Type} {M : Machine Q α β}
    {q : Q} {x : ℕ → α} {y : ℕ → β}
    (h : ∀ b, ∃ i ≥ b, ∃ l ≥ b, M.out (chunk x 0 i) q = chunk y 0 l) :
    M.Emits q x y := by
  constructor
  · intro n
    obtain ⟨i,hi,l,_,e⟩ := h n
    have u : M.count x q i = l := by rw [count,e,chunk_length]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← u,count_add,chunk_add,Nat.zero_add,out_append,chunk_add] at e
    exact List.append_inj_left e (by rw [chunk_length]; rfl)
  · intro b
    obtain ⟨i,_,l,hl,e⟩ := h b
    exact ⟨i,by rwa [count,e,chunk_length]⟩

private def unpack : Machine Unit Letter Bool where
  step _ _ := ()
  write _ a := pair a

theorem unpack_pairs : Transduces u tau := by
  refine ⟨Unit,inferInstance,unpack,(),Machine.emits_of_prefixes ?_⟩
  intro n
  refine ⟨n,le_rfl,2*n,by omega,?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chunk_last,Nat.zero_add,Machine.out_append,ih,Machine.out_single,
        Nat.mul_succ,chunk_add tau,Nat.zero_add,pairs]
    rfl

private def delete : Machine Letter Bool Bool where
  step q _ := match q with | A => B | B => C | C => A
  write q x := match q with | A | B => [x] | C => []

theorem delete_thirds : Transduces sigma tau := by
  refine ⟨Letter,inferInstance,delete,A,Machine.emits_of_prefixes ?_⟩
  intro n
  refine ⟨3*n,by omega,2*n,by omega,?_⟩
  suffices h : delete.run (chunk sigma 0 (3*n)) A = A ∧
      delete.out (chunk sigma 0 (3*n)) A = chunk tau 0 (2*n) from h.2
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,chunk_add sigma,chunk_add tau,
      Nat.zero_add,Nat.zero_add,Machine.run_append,Machine.out_append,ih.1,ih.2]
    constructor
    · rfl
    congr 1
    change [sigma (3*n),sigma (3*n+1)] = [tau (2*n),tau (2*n+1)]
    rw [tau_even,tau_odd]

private def difference : Machine (Option Bool) Bool Bool where
  step _ x := some x
  write q x := match q with | none => [] | some y => [xor y x]

theorem differences : Transduces thue sigma := by
  refine ⟨Option Bool,inferInstance,difference,none,Machine.emits_of_prefixes ?_⟩
  intro n
  refine ⟨n+1,by omega,n,le_rfl,?_⟩
  suffices h : difference.run (chunk thue 0 (n+1)) none = some (thue n) ∧
      difference.out (chunk thue 0 (n+1)) none = chunk sigma 0 n from h.2
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [chunk_last thue,Nat.zero_add,Machine.run_append,Machine.out_append,ih.1,ih.2,
      Machine.run_single,Machine.out_single,chunk_last sigma,Nat.zero_add]
    constructor
    · rfl
    congr 1
    change [xor (thue n) (thue (n+1))] = [sigma n]
    rw [thue]
    cases thue n <;> cases sigma n <;> rfl

private def integrate : Machine (Option Bool) Bool Bool where
  step q x := some (xor (q.getD false) x)
  write q x := match q with | none => [false,x] | some y => [xor y x]

theorem integrate_differences : Transduces sigma thue := by
  refine ⟨Option Bool,inferInstance,integrate,none,Machine.emits_of_prefixes ?_⟩
  intro n
  refine ⟨n+1,by omega,n+2,by omega,?_⟩
  suffices h : integrate.run (chunk sigma 0 (n+1)) none = some (thue (n+1)) ∧
      integrate.out (chunk sigma 0 (n+1)) none = chunk thue 0 (n+2) from h.2
  induction n with
  | zero =>
    change some (xor false (sigma 0)) = some (xor false (sigma 0)) ∧
      [false,sigma 0] = [false,xor false (sigma 0)]
    cases sigma 0 <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [chunk_last sigma,Nat.zero_add,Machine.run_append,Machine.out_append,ih.1,ih.2,
      Machine.run_single,Machine.out_single]
    rw [show n+1+2=n+2+1 by omega,chunk_last thue 0 (n+2),Nat.zero_add]
    exact ⟨rfl,rfl⟩

/-- Question 18. The deleted letters cannot be recovered by any such machine. -/
theorem no_recovery : ¬ Transduces tau sigma := by
  intro f
  obtain ⟨Q,hQ,M,q,h⟩ := unpack_pairs.trans f
  exact Machine.impossible h

/-- A concrete intermediate degree, including the full nonperiodicity assertion. -/
theorem strict_transduct :
    Transduces thue tau ∧ ¬ UltimatelyPeriodic tau ∧ ¬ Transduces tau thue :=
  ⟨differences.trans delete_thirds,tau_aperiodic,
    fun f => no_recovery (f.trans differences)⟩

/-- Shallit's problem 11 and question 17 of Endrullis et al. -/
theorem thue_morse_not_prime : ¬ PrimeWord thue := by
  intro h
  exact strict_transduct.2.2 ((h tau strict_transduct.1).resolve_left tau_aperiodic)

#print axioms thue_pair
#print axioms integrate_differences
#print axioms no_recovery
#print axioms strict_transduct
#print axioms thue_morse_not_prime

end Morse
