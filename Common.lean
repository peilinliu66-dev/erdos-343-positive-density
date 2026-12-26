import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SmallDensity
open Finset
/-- A finite arithmetic segment supported on labelled occurrences. -/
def Segment {ι : Type*} (f : ι → ℕ) (S : Finset ι) (b d L : ℕ) : Prop :=
  ∀ k ≤ L, ∃ T ⊆ S, ∑ i ∈ T, f i = b + k * d

def DenseIn {ι : Type*} (f : ι → ℕ) (A : Set ι) (K : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ S : Finset ι, (∀ i ∈ S, i ∈ A) ∧
    N ≤ K * S.card ∧ ∀ i ∈ S, f i ≤ N
def Progression (f : ℕ → ℕ) : Prop :=
  ∃ b d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ U : Finset ℕ, ∑ i ∈ U, f i = b + k * d
def Separated (f : ℕ → ℕ) (A : Set ℕ) (D : ℕ) : Prop :=
  ∀ U V : Finset ℕ, (∀ i ∈ U, i ∈ A) → (∀ i ∈ V, i ∈ A) →
    (∑ i ∈ U, f i) ≤ (∑ i ∈ V, f i) + D →
    (∑ i ∈ V, f i) ≤ (∑ i ∈ U, f i) + D →
    (∑ i ∈ U, f i) = (∑ i ∈ V, f i)
end SmallDensity
