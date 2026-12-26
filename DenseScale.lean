import EGZ
import Extension

/-!
# A scale with a dense unused tail

Write a(t) for the number of labels in A of value at most t. Under the
negation of subcompleteness these numbers are finite. Minimize K a(t) - t
where it is nonnegative. At a minimizer N, every larger scale t provides
at least (t - N)/K labels of value strictly above N. This avoids any
upper density hypothesis, including an upper bound at the seed scale.
-/

namespace SmallDensity
open Finset

theorem free_scale {f : ℕ → ℕ} {A : Set ℕ} {K : ℕ}
    (pos : ∀ i, 0 < f i) (no : ¬ Progression f) (dense : DenseIn f A K) :
    ∃ N : ℕ, 0 < N ∧
      (∃ S : Finset ℕ, (∀ i ∈ S, i ∈ A) ∧ N ≤ K * S.card ∧ ∀ i ∈ S, f i ≤ N) ∧
      ∀ t ≥ N, ∃ T : Finset ℕ,
        (∀ i ∈ T, i ∈ A ∧ N < f i ∧ f i ≤ t) ∧ t ≤ N + K * T.card := by
  classical
  obtain ⟨M, ample⟩ := dense
  have cover (t : ℕ) : ∃ T : Finset ℕ, ∀ i, i ∈ T ↔ i ∈ A ∧ f i ≤ t := by
    obtain ⟨V, hV⟩ := low_cover f pos no (t + 1)
    refine ⟨V.filter (fun i => i ∈ A ∧ f i ≤ t), fun i => ?_⟩
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨hV i (Nat.lt_succ_of_le h.2), h⟩⟩
  choose F hF using cover
  have lower (t : ℕ) (ht : M ≤ t) : t ≤ K * (F t).card := by
    obtain ⟨W, hW, hw, bound⟩ := ample t ht
    exact hw.trans (Nat.mul_le_mul_left _ (card_le_card (show W ⊆ F t from
      fun i hi => (hF t i).mpr ⟨hW i hi, bound i hi⟩)))
  have existsVal : ∃ z : ℕ, ∃ n : ℕ, M + 1 ≤ n ∧ K * (F n).card - n = z :=
    ⟨_, M + 1, le_rfl, rfl⟩
  obtain ⟨N, hN, eq⟩ := Nat.find_spec existsVal
  refine ⟨N, by omega, ample N (by omega), fun t ht => ?_⟩
  have best : Nat.find existsVal ≤ K * (F t).card - t :=
    Nat.find_min' existsVal ⟨t, hN.trans ht, rfl⟩
  refine ⟨F t \ F N, ?_, ?_⟩
  · intro i hi
    obtain ⟨hit, hiN⟩ := mem_sdiff.mp hi
    obtain ⟨ha, le⟩ := (hF t i).mp hit
    exact ⟨ha, lt_of_not_ge (fun h => hiN ((hF N i).mpr ⟨ha, h⟩)), le⟩
  · have base := lower N (by omega)
    have later := lower t (by omega)
    have total : (F t).card ≤ (F N).card + (F t \ F N).card := by
      have diff := le_card_sdiff (F N) (F t)
      omega
    have cost := Nat.mul_le_mul_left K total
    rw [Nat.mul_add] at cost
    omega

/-- The excess labels above N suffice for an extension, even after removing
all V labels used since the initial seed. -/
private theorem unused {f : ℕ → ℕ} {A : Set ℕ} {K B N L : ℕ}
    {V : Finset ℕ} (hK : 0 < K) (scale : N ≤ B * L) (bill : V.card ≤ L)
    (tail : ∀ t ≥ N, ∃ T : Finset ℕ,
      (∀ i ∈ T, i ∈ A ∧ N < f i ∧ f i ≤ t) ∧ t ≤ N + K * T.card) :
    ∃ T : Finset ℕ, Disjoint V T ∧ N ≤ T.card ∧
      ∀ i ∈ T, i ∈ A ∧ N < f i ∧ f i ≤ K * (2 * B + 1) * L := by
  have enough : N + K * (N + L) ≤ K * (2 * B + 1) * L := by
    have h := Nat.mul_le_mul_left K (show N + N + L ≤ (2 * B + 1) * L by
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      omega)
    rw [← Nat.mul_assoc] at h
    rw [Nat.add_assoc, Nat.mul_add K N (N + L)] at h
    exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left N hK) _) h
  obtain ⟨T, vals, size⟩ := tail (K * (2 * B + 1) * L) (by omega)
  have big := Nat.le_of_mul_le_mul_left (show K * (N + L) ≤ K * T.card by omega) hK
  refine ⟨T \ V, disjoint_sdiff, ?_, fun i hi => vals i (mem_sdiff.mp hi).1⟩
  have diff := le_card_sdiff V T
  omega

/-- Extend a finite seed while charging only indices used above the seed scale. -/
theorem from_seed {f : ℕ → ℕ} {A : Set ℕ} {K B N : ℕ}
    (hK : 0 < K) (hN : 0 < N)
    (tail : ∀ t ≥ N, ∃ T : Finset ℕ,
      (∀ i ∈ T, i ∈ A ∧ N < f i ∧ f i ≤ t) ∧ t ≤ N + K * T.card)
    (sep : Separated f A (2 * (K * (2 * B + 1))))
    {b d L₀ : ℕ} {S : Finset ℕ}
    (inside : ∀ i ∈ S, i ∈ A) (low : ∀ i ∈ S, f i ≤ N)
    (hd : 0 < d) (small : d ≤ N) (scale : N ≤ B * L₀)
    (seed : Segment f S b d L₀) : Progression f := by
  let C := K * (2 * B + 1)
  have hC : 0 < C := Nat.mul_pos hK (Nat.succ_pos _)
  have hL : 0 < L₀ := by
    by_contra! h
    rw [show L₀ = 0 by omega, Nat.mul_zero] at scale
    omega
  have step : 2 * C < d := large_step sep inside seed hd hL
  have run (j : ℕ) :
      ∃ (V : Finset ℕ) (L : ℕ), (∀ i ∈ S ∪ V, i ∈ A) ∧ L₀ ≤ L ∧ j ≤ L ∧
        V.card ≤ L ∧ Segment f (S ∪ V) b d L := by
    induction j with
    | zero =>
      refine ⟨∅, L₀, ?_⟩
      rw [union_empty]
      exact ⟨inside, le_rfl, Nat.zero_le _, by simp, seed⟩
    | succ j ih =>
      obtain ⟨V, L, hv, growth, reached, count, seg⟩ := ih
      have nl := scale.trans (Nat.mul_le_mul_left _ growth)
      obtain ⟨T, away, size, vals⟩ := unused hK nl count tail
      obtain ⟨U, hu, nonempty, q, hq, up, lo⟩ :=
        near_block f T C d L hC step (small.trans size) (fun i hi => (vals i hi).2.2)
      have fresh : Disjoint (S ∪ V) U := by
        rw [disjoint_union_left]
        exact ⟨disjoint_left.mpr fun i hi hi' =>
          (vals i (hu hi')).2.1.not_ge (low i hi), away.mono_right hu⟩
      have huA : ∀ i ∈ U, i ∈ A := fun i hi => (vals i (hu hi)).1
      have weight := lock_block sep hv seg fresh huA hq up lo
      have bill := pay_block hd (fun i hi => small.trans (vals i (hu hi)).2.1.le) weight
      have progress := (card_pos.mpr nonempty).trans_le bill
      have used := card_union_le V U
      refine ⟨V ∪ U, L + q, ?_⟩
      rw [← union_assoc]
      refine ⟨?_, by omega, by omega, by omega, ?_⟩
      · intro i hi
        exact (mem_union.mp hi).elim (hv i) (huA i)
      · exact shift_segment seg fresh (weight.trans (Nat.mul_comm _ _)) hq
  refine ⟨b, d, hd, fun j => ?_⟩
  obtain ⟨_, _, _, _, hj, _, seg⟩ := run j
  obtain ⟨U, _, sum⟩ := seg j hj
  exact ⟨U, sum⟩

end SmallDensity
