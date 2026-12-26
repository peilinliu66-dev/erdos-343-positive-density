import EGZ

/-!
# Extending a finite progression from a bounded reserve

If all unused values lie between the step d and the initial length L,
an EGZ block of d new indices extends the length by at least d. The
upper bound ensures that the shifted copy overlaps the current segment.
-/

namespace SmallDensity
open Finset

/-- Grow a progression of length L to length t using a disjoint reserve. -/
theorem boost {f : ℕ → ℕ} {S R : Finset ℕ} {b d L t : ℕ} (hd : 0 < d) (hlt : L ≤ t)
    (hf : ∀ i ∈ R, d ≤ f i ∧ f i ≤ L) (fresh : Disjoint S R)
    (reserve : t + 2 * d ≤ R.card) (seg : Segment f S b d L) :
    Segment f (S ∪ R) b d t := by
  -- Each index already consumed is paid for by a unit of extra length.
  have grow (m : ℕ) (hm : L + m ≤ t) :
      ∃ V ⊆ R, ∃ H : ℕ, L + m ≤ H ∧ L + V.card ≤ H ∧ Segment f (S ∪ V) b d H := by
    induction m with
    | zero => exact ⟨∅, empty_subset _, L, by simp, by simp, by simpa using seg⟩
    | succ m ih =>
      obtain ⟨V, sub, H, base, cost, run⟩ := ih (by omega)
      by_cases done : L + (m + 1) ≤ H
      · exact ⟨V, sub, H, done, cost, run⟩
      have enough : 2 * d ≤ (R \ V).card := by
        rw [card_sdiff_of_subset sub]
        omega
      obtain ⟨U, hu, card, q, lo, hi, sum⟩ := reserve_block f d d L (R \ V) hd enough
        (fun i h => hf i (mem_sdiff.mp h).1)
      have dis : Disjoint (S ∪ V) U := by
        refine disjoint_left.mpr fun i h hi => ?_
        obtain ⟨hr, hv⟩ := mem_sdiff.mp (hu hi)
        exact (mem_union.mp h).elim (fun hs => disjoint_left.mp fresh hs hr) hv
      refine ⟨V ∪ U, union_subset sub (hu.trans sdiff_subset), H + q, by omega, ?_, ?_⟩
      · have := card_union_le V U
        omega
      · rw [← union_assoc]
        exact shift_segment run dis sum (by omega)
  obtain ⟨V, sub, H, endpt, _, run⟩ := grow (t - L) (by omega)
  intro k hk
  obtain ⟨W, subW, eq⟩ := run k (by omega)
  exact ⟨W, subW.trans (union_subset_union (Subset.refl _) sub), eq⟩

end SmallDensity
