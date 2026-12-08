import Mathlib

open scoped BigOperators

abbrev FiveNodeFourCycles.Position (L : ℕ) := Fin 4 × Fin L

/-- Adding the base order to each offset cancels in the internal cycle weight. -/
def FiveNodeFourCycles.weight {L : ℕ} [NeZero L]
    (offset : FiveNodeFourCycles.Position L → ℤ) (x : FiveNodeFourCycles.Position L) : ℤ :=
  offset (x.1, x.2 - 1) - offset (x.1, x.2 + 1)

/-- The magnitude of a nonzero weight identifies the label of its attachment vertex. -/
def FiveNodeFourCycles.attachmentLabels {L : ℕ} [NeZero L]
    (offset : FiveNodeFourCycles.Position L → ℤ) : Finset ℤ :=
  (Finset.univ.image fun x => |FiveNodeFourCycles.weight offset x|).erase 0

/-- Sum the actual ornament labels in the signed class of weight a. -/
def FiveNodeFourCycles.labelSum {L : ℕ} [NeZero L] (n : ℕ)
    (offset : FiveNodeFourCycles.Position L → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => FiveNodeFourCycles.weight offset x = a),
    ((n : ℤ) + offset x)

/-- The signed balance conditions for four directed L-cycles with five attachment
vertices under the unshifted weighted sum. An edgeless base realizes any such labeling. -/
def FiveNodeFourCycles.feasibleLengths : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (n : ℕ) (offset : FiveNodeFourCycles.Position L → ℤ),
      Set.BijOn offset Set.univ
        (Set.Icc (1 : ℤ) (Fintype.card (FiveNodeFourCycles.Position L) : ℤ)) ∧
      (FiveNodeFourCycles.attachmentLabels offset).card = 5 ∧
      ∀ a ∈ FiveNodeFourCycles.attachmentLabels offset,
        a ≤ (n : ℤ) ∧
          FiveNodeFourCycles.labelSum n offset a = FiveNodeFourCycles.labelSum n offset (-a)}

/-- Question 1.10 at p = 4 and s = 5, including attainment and the lower bound. -/
def wishpool_target_prop : Prop :=
  IsLeast FiveNodeFourCycles.feasibleLengths 5
