import Common

namespace SmallDensity
open Finset

/-- Choose the m smallest labelled values, breaking ties arbitrarily. -/
theorem order_cut (g : ℕ → ℕ) (S : Finset ℕ) (m : ℕ) (hm : m ≤ S.card) :
    ∃ A ⊆ S, A.card = m ∧ ∀ i ∈ A, ∀ j ∈ S \ A, g i ≤ g j := by
  induction m generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx, least⟩ := S.exists_min_image g (card_pos.mp (by omega))
    have size := card_erase_add_one hx
    obtain ⟨A, sub, count, cut⟩ := ih (S.erase x) (by omega)
    have fresh : x ∉ A := fun h => notMem_erase x S (sub h)
    refine ⟨insert x A, insert_subset_iff.mpr ⟨hx, sub.trans (erase_subset x S)⟩,
      by rw [card_insert_of_notMem fresh, count], ?_⟩
    intro i hi j hj
    obtain ⟨hjs, hjx⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp hi with rfl | hi
    · exact least j hjs
    · have ne : j ≠ x := fun h => hjx (mem_insert.mpr (.inl h))
      exact cut i hi j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne, hjs⟩,
        fun h => hjx (mem_insert_of_mem h)⟩)

end SmallDensity
