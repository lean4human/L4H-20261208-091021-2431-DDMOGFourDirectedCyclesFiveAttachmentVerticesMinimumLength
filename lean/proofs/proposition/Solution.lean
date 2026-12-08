-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFourCycles

open D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments

private theorem feasible_iff_attachment {L : ℕ} :
    L ∈ FiveNodeFourCycles.feasibleLengths ↔
      ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
        ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
          (h : WeightedSum.Positions 4 L → ℤ),
          Std.Asymm G.Adj ∧ AceskaLortRippergerSparsest14.IsDDMLabeling G g ∧
            WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles 4 L) h := by
  constructor
  · rintro ⟨hL, n, offset, hOffset⟩
    let : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hOffset' : WeightedSum.CycleLabelAt 5 n offset := hOffset
    have hLabels : WeightedSum.CycleLabelAt 5 (Fintype.card (Fin n)) offset := by
      simpa only [Fintype.card_fin] using hOffset'
    obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG
      (edgeless_ddm n)).mp ⟨offset, hLabels⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, edgeless_ddm n, hh⟩
  · rintro ⟨hL, V, _, G, g, h, hG, hg, hh⟩
    let : NeZero L := ⟨by omega⟩
    obtain ⟨offset, hOffset⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, hh⟩
    exact ⟨hL, Fintype.card V, offset, hOffset⟩

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hBounds, hPentagons⟩ := DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum
  obtain ⟨hG, hg, h, hh⟩ := hPentagons
  refine ⟨feasible_iff_attachment.mpr
    ⟨by decide, Fin 5, inferInstance, ⊥, fun i => i.val + 1, h, hG, hg, hh⟩, ?_⟩
  intro L hL
  obtain ⟨hLength, _, _, G, g, h, hG, hg, hh⟩ := feasible_iff_attachment.mp hL
  exact ((hBounds G g hG hg).2 L ⟨hLength, h, hh⟩).2
