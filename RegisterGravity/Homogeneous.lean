import RegisterGravity.RouteB

/-!
# No cell differs from another (Postulate 2)

After its four clauses on cells and rings, Postulate 2 says: "No cell differs from another: some map
of the cells that keeps the largest rings carries any cell to any other and leaves every law
unchanged.  No law depends on the direction in which a ring passes through a cell.  Every largest
ring is a closed geodesic of space, made of its cells as segments of length `ℓ_c`."  This file
concerns the first of these clauses.  A
**symmetry** of a register is a map of the cells onto themselves, with a map of the largest rings,
that keeps which cells lie on which ring (`Symmetry`).

The clause has two parts.  The first, that some symmetry carries any cell to any other, is a
property of the register, `Horizon.Homogeneous`; `Models.lean`, `DiffSet.lean` and `Singer.lean`
build registers that have it, for every prime-power order.  A symmetry carries opposite cells
to opposite cells (`Symmetry.cellMap_opp`), so it acts on the points of the plane of
`Projective.lean`, and with the clause the plane's symmetries carry any point to any other
(`Main.plane_symmetries`).  The second, that the symmetry leaves
every law unchanged, concerns the laws.  `Symmetry.lean` states the laws as functions of the
register, of the crossing of a ring with a cell, and takes the whole clause as its hypothesis
`hsym`; with the clause on directions it derives the symmetry of space (Sec. II): every law is the
same at every place and in every direction of the space the rings describe, whatever the drawing
(`Symmetry.laws_same`, `Symmetry.lawAt_same`).

Until v18-40 the clause also asked that the map keep the positions of the cells along the rings up
to one common shift, and the structure carried that as a field; no theorem used it, and the paper
(-6-38-27) drops the words.
-/

open Finset

namespace Horizon

variable {L : ℕ} (H : Horizon L)

/-- **A symmetry of the register**: a map of the cells onto themselves, with a map of the largest
rings, that keeps which cells lie on which ring. -/
structure Symmetry where
  /-- where each cell goes -/
  cellMap : H.Cell ≃ H.Cell
  /-- where each ring goes -/
  loopMap : H.Loop ≃ H.Loop
  /-- a cell lies on a ring exactly when its image lies on the ring's image -/
  mem_iff : ∀ l x, x ∈ H.cells l ↔ cellMap x ∈ H.cells (loopMap l)

/-- **The register's part of the clause of Postulate 2 that no cell differs from another**: some
symmetry of the register carries any cell to any other. -/
def Homogeneous : Prop := ∀ x y : H.Cell, ∃ s : H.Symmetry, s.cellMap x = y

/-- **A symmetry carries opposite cells to opposite cells** (Sec. II, "The count").  A cell `x`
lies on `L/2 ≥ 2` largest rings (`two_mul_card_through`, `four_le`), and each of them holds `x`
and its opposite (`opp_mem`).  The images of two of these rings under the symmetry `s` are two
different rings, and both hold the image of `x` and the image of its opposite.  The two images
differ, and two cells that are not opposite lie on exactly one largest ring (`unique_loop`).  So
the image of the opposite of `x` is the opposite of the image of `x`.  The statement takes no
premise: it holds for every symmetry of every register.  `Main.plane_symmetries` uses it to let a
symmetry act on the points of the plane, the opposite pairs. -/
theorem Symmetry.cellMap_opp (s : H.Symmetry) (x : H.Cell) :
    s.cellMap (H.opp x) = H.opp (s.cellMap x) := by
  have h2 := H.two_mul_card_through H.four_le x
  have hcard : 1 < (H.through x).card := by have := H.four_le; omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.1 hcard
  rw [H.mem_through] at hl₁ hl₂
  by_contra hno
  have hne' : s.cellMap (H.opp x) ≠ s.cellMap x := fun h => H.opp_ne x (s.cellMap.injective h)
  have := H.unique_loop (s.cellMap x) (s.cellMap (H.opp x)) (s.loopMap l₁) (s.loopMap l₂) hne'
    hno ((s.mem_iff l₁ x).1 hl₁) ((s.mem_iff l₁ _).1 (H.opp_mem l₁ x hl₁))
    ((s.mem_iff l₂ x).1 hl₂) ((s.mem_iff l₂ _).1 (H.opp_mem l₂ x hl₂))
  exact hne (s.loopMap.injective this)

end Horizon
