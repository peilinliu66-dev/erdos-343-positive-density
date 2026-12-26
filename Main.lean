import Split
import Extension
import Seed

/-!
# Positive linear density with no prescribed threshold

The constant K may be arbitrarily large. Terms are positive and labelled.
No monotonicity, bounded multiplicity or rate of convergence is required.
-/

namespace SmallDensity
open Finset

/-- Extend a seed at a sparse scale by repeatedly taking fresh blocks.
The sparse scale N stays fixed. Abundance can be tested at any larger
scale C * L. -/
theorem from_seed {f : ℕ → ℕ} {A : Set ℕ} {K B N : ℕ}
    (hK : 0 < K) (hN : 0 < N)
    (sparse : ∀ S : Finset ℕ, (∀ i ∈ S, f i ≤ N) → S.card < 512 * N)
    (dense : ∀ t ≥ N, ∃ S : Finset ℕ, (∀ i ∈ S, i ∈ A) ∧
      t ≤ K * S.card ∧ ∀ i ∈ S, f i ≤ t)
    (sep : Separated f A (2 * (K * (1025 * B + 1))))
    {b d L₀ : ℕ} {S : Finset ℕ}
    (inside : ∀ i ∈ S, i ∈ A) (low : ∀ i ∈ S, f i ≤ N)
    (hd : 0 < d) (small : d ≤ N) (scale : N ≤ B * L₀)
    (seed : Folkman.Segment f S b d L₀) : Progression f := by
  let C := K * (1025 * B + 1)
  have hC : 0 < C := Nat.mul_pos hK (Nat.succ_pos _)
  have bc : B ≤ C := le_trans (by omega : B ≤ 1025 * B + 1) (Nat.le_mul_of_pos_left _ hK)
  have hL : 0 < L₀ := by
    by_contra! h
    rw [show L₀ = 0 by omega, Nat.mul_zero] at scale
    omega
  have step : 2 * C < d := large_step sep inside seed hd hL
  have run (j : ℕ) :
      ∃ (V : Finset ℕ) (L : ℕ), (∀ i ∈ V, i ∈ A) ∧ L₀ ≤ L ∧ j ≤ L ∧
        V.card ≤ 512 * N + L ∧ Folkman.Segment f V b d L := by
    induction j with
    | zero =>
      have base := sparse S low
      exact ⟨S, L₀, inside, le_rfl, Nat.zero_le _, by omega, seed⟩
    | succ j ih =>
      obtain ⟨V, L, hv, growth, reached, count, seg⟩ := ih
      have nl := scale.trans (Nat.mul_le_mul_left _ growth)
      have avail := dense (C * L) (nl.trans (Nat.mul_le_mul_right _ bc))
      obtain ⟨T, away, size, vals⟩ := supply hK sparse avail nl count
      obtain ⟨U, hu, nonempty, q, hq, up, lo⟩ :=
        near_block f T C d L hC step (small.trans size) (fun i hi => (vals i hi).2.2)
      have fresh := away.mono_right hu
      have huA : ∀ i ∈ U, i ∈ A := fun i hi => (vals i (hu hi)).1
      have weight := lock_block sep hv seg fresh huA hq up lo
      have bill := pay_block hd (fun i hi => small.trans (vals i (hu hi)).2.1.le) weight
      have progress := (card_pos.mpr nonempty).trans_le bill
      have used := card_union_le V U
      refine ⟨V ∪ U, L + q, ?_, by omega, by omega, by omega, ?_⟩
      · intro i hi
        exact (mem_union.mp hi).elim (hv i) (huA i)
      · exact shift_segment seg fresh (weight.trans (Nat.mul_comm _ _)) hq
  refine ⟨b, d, hd, fun j => ?_⟩
  obtain ⟨_, _, _, _, hj, _, seg⟩ := run j
  obtain ⟨U, _, sum⟩ := seg j hj
  exact ⟨U, sum⟩


/-- Every positive lower linear counting bound suffices.
K is chosen for the particular sequence. -/
theorem progression_of_dense (f : ℕ → ℕ) (K : ℕ) (hK : 0 < K)
    (pos : ∀ i, 0 < f i) (dense : DenseIn f Set.univ K) : Progression f := by
  by_contra no
  obtain ⟨k, hk, separate⟩ := split_separated f K hK pos dense no
  obtain ⟨B, _, seed⟩ := make_seed k hk
  obtain ⟨A, ⟨M, ample⟩, sep⟩ := separate (2 * (k * (1025 * B + 1)))
  obtain ⟨N, large, sparse⟩ := sparse_scale pos no (M + 1)
  have hn : 0 < N := by omega
  obtain ⟨S, inside, count, low⟩ := ample N (by omega)
  obtain ⟨b, d, L, hd, small, size, seg⟩ :=
    seed f S N hn count (fun i hi => ⟨pos i, low i hi⟩)
  exact no (from_seed hk hn sparse (fun t ht => ample t (by omega))
    sep inside low hd small size seg)

end SmallDensity

