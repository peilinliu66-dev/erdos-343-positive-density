import Folkman
namespace SmallDensity
open Finset
def DenseIn (f : ℕ → ℕ) (A : Set ℕ) (K : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ S : Finset ℕ, (∀ i ∈ S, i ∈ A) ∧
    N ≤ K * S.card ∧ ∀ i ∈ S, f i ≤ N
def Progression (f : ℕ → ℕ) : Prop :=
  ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ U : Finset ℕ, ∑ i ∈ U, f i = b + k * d
def Separated (f : ℕ → ℕ) (A : Set ℕ) (D : ℕ) : Prop :=
  ∀ U V : Finset ℕ, (∀ i ∈ U, i ∈ A) → (∀ i ∈ V, i ∈ A) →
    (∑ i ∈ U, f i) ≤ (∑ i ∈ V, f i) + D →
    (∑ i ∈ V, f i) ≤ (∑ i ∈ U, f i) + D →
    (∑ i ∈ U, f i) = (∑ i ∈ V, f i)
end SmallDensity
