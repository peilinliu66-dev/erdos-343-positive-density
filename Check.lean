import Corollaries

/-!
These tests expand both predicates into finite sets of occurrence indices.
They do not assume any growth bound on individual values or on multiplicities.
-/

example : ∀ A : ℕ → ℕ, (∀ i, 0 < A i) →
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ s : Finset ℕ, c * (N : ℝ) ≤ (s.card : ℝ) ∧ ∀ i ∈ s, A i ≤ N) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, A i = a + k * d :=
  Erdos343.erdos_343

example (A : ℕ → ℕ) (pos : ∀ i, 0 < A i)
    (c : ℝ) (hc : 0 < c)
    (count : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : Finset ℕ,
      c * (N : ℝ) ≤ (s.card : ℝ) ∧ ∀ i ∈ s, A i ≤ N) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, A i = a + k * d :=
  Erdos343.erdos_343_eventually A pos c hc count

example (A : ℕ → ℕ) (pos : ∀ i, 0 < A i)
    (M : ℝ) (hM : 0 < M) (growth : ∀ i : ℕ, (A i : ℝ) ≤ M * ((i : ℝ) + 1)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ s : Finset ℕ, ∑ i ∈ s, A i = a + k * d :=
  Erdos343.folkman_linear A pos M hM ⟨0, fun i _ => growth i⟩

#print axioms Erdos343.folkman_linear
#print axioms Erdos343.erdos_343
#print axioms Erdos343.erdos_343_eventually

#print axioms Erdos343.finite_block
#print axioms Erdos343.indexed_density
#print axioms Erdos343.linear_threshold
