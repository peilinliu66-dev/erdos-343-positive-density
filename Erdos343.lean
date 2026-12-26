import Main
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Erdős problem 343

The sequence labels each occurrence. Counting indices permits repeated values
and infinite multiplicities. The density coefficient may depend on the sequence.

Statement reference:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/343.lean
-/

namespace Erdos343

/-- A finite collection of indices witnessing the required lower bound at scale N. -/
def CountAtLeast (A : ℕ → ℕ) (c : ℝ) (N : ℕ) : Prop :=
  ∃ s : Finset ℕ, c * (N : ℝ) ≤ (s.card : ℝ) ∧ ∀ i ∈ s, A i ≤ N

/-- Every term of a fixed infinite arithmetic progression is a sum over distinct indices. -/
def IsSubcomplete (A : ℕ → ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, A i = a + k * d

/-- The bound with any positive real coefficient need only hold eventually. -/
theorem erdos_343_eventually (A : ℕ → ℕ) (pos : ∀ i, 0 < A i)
    (c : ℝ) (hc : 0 < c)
    (count : ∃ N₀ : ℕ, ∀ N ≥ N₀, CountAtLeast A c N) :
    IsSubcomplete A := by
  let K : ℕ := ⌈1 / c⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (one_div_pos.mpr hc)
  have hKc : 1 ≤ (K : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil (1 / c))
  apply SmallDensity.progression_of_dense A K hK pos
  obtain ⟨N₀, h⟩ := count
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨s, hcard, hval⟩ := h N hN
  refine ⟨s, fun _ _ => Set.mem_univ _, ?_, hval⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  calc
    (N : ℝ) ≤ ((K : ℝ) * c) * N := le_mul_of_one_le_left (Nat.cast_nonneg _) hKc
    _ = (K : ℝ) * (c * N) := mul_assoc _ _ _
    _ ≤ (K : ℝ) * s.card := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)

/-- Folkman's conjecture for a multiset with a positive linear lower bound. -/
theorem erdos_343 : ∀ A : ℕ → ℕ, (∀ i, 0 < A i) →
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → CountAtLeast A c N) →
    IsSubcomplete A := by
  rintro A pos ⟨c, hc, count⟩
  exact erdos_343_eventually A pos c hc ⟨1, count⟩

end Erdos343
