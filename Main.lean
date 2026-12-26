import Split
import DenseScale
import Seed

/-!
# Positive linear density with no prescribed threshold

The constant K may be arbitrarily large. Terms are positive and labelled.
No monotonicity, bounded multiplicity or rate of convergence is required.
-/

namespace SmallDensity
open Finset

/-- Every positive lower linear counting bound suffices.
K is chosen for the particular sequence. -/
theorem progression_of_dense (f : ℕ → ℕ) (K : ℕ) (hK : 0 < K)
    (pos : ∀ i, 0 < f i) (dense : DenseIn f Set.univ K) : Progression f := by
  by_contra no
  obtain ⟨k, hk, separate⟩ := split_separated f K hK pos dense no
  obtain ⟨B, _, seed⟩ := make_seed k hk
  obtain ⟨A, denseA, sep⟩ := separate (2 * (k * (2 * B + 1)))
  obtain ⟨N, hn, ⟨S, inside, count, low⟩, tailN⟩ := free_scale pos no denseA
  obtain ⟨b, d, L, hd, small, size, seg⟩ :=
    seed f S N hn count (fun i hi => ⟨pos i, low i hi⟩)
  exact no (from_seed hk hn tailN sep inside low hd small size seg)

end SmallDensity
