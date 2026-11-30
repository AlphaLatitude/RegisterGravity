import RegisterGravity.RouteB
import RegisterGravity.Qubit
import RegisterGravity.Symmetry
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A ring's string, the lap, the bits that move, the two senses, and the bit a string keeps (Sec. II)

Formal counterpart of seven sentences of Sec. II, each quoted in the list below, and of Postulate
1's tick clause: the bits move, and a reading is local (Sec. II and Sec. IV.A).  The step, the own
count and the string after `k` ticks (`Register.Strings.step`, `Register.Strings.own`,
`Register.Strings.after`, `Register.Strings.own_count`, `Register.Strings.state_in_step`) stand in
`Qubit.lean`, before the free tick, which speaks of them.

* `Horizon.ringStrings`, `Horizon.card_ring`: "By the definition of a cell, every ring carries
  exactly one string: each of its cells holds one bit of it, and those bits form a string of
  Postulate 1".  A cell holds one bit of each ring through it (Sec. II's definition of a cell), so
  what the cells hold is a bit for every pair of a cell and a ring through it.  That is the same
  as a family of strings, one for each ring, each with one bit on each of the ring's `L` cells.
* `Register.Strings.bits_move`, its last two parts: "`L` ticks of the shift make one lap of a
  largest ring".  One lap of `L` ticks returns the string, and after `k` ticks with `0 < k < L` no
  bit sits where it sat (`Main.lap` states it under the premise `Sources.P1.shift`).
* `Register.Strings.after_of_shift`: Postulate 1's "The shift moves every bit of a string one cell
  along its ring per tick" for a free string, the premise `Sources.P1.shift` on the bits in time,
  gives the string after `k` ticks in closed form, `Register.Strings.after`.
* `Register.Strings.bits_move`, `Register.Strings.cell_meets_each_bit`,
  `Register.Strings.cell_frequency`, `Register.Strings.count_after`: after `k` ticks the bit that
  sat on a cell sits `k` cells on in the string's sense, and for `0 < k < L` no bit sits where it
  sat.  A reading at a cell returns the bit that the cell holds at that tick, and in one lap the
  shift brings each of the string's `L` bits to every cell once, so at every single cell the
  outcome `1` shows at `m` of the lap's `L` ticks, `m` the number of 1s: the probability `m/L` is
  present at one cell, and the bit of a given place shows there at one tick in `L`.  The number of
  1s is the same at every tick.  No further number keeps the azimuth for a string or for a cell.
* `Register.Strings.no_first_cell`, `Register.Strings.no_count_from_cell`,
  `Register.Strings.numbering_start`: "Every law is the same at every cell and on every ring
  through it (Postulate 2), so one that marked a cell of a ring as its first would mark them all:
  no law gives a ring a first cell."  A law that obeys Postulate 2's two clauses on laws marks no
  cell of a ring, and whatever it
  reads of a place counted from a first cell it reads the same at every place, wherever the first
  cell is put.  A numbering of the cells of a ring is a choice of where it starts: starting it
  elsewhere gives another numbering, with the same order, and changes a difference of own counts
  by a constant.
* `Horizon.Positions.two_senses`: "a translation along a ring can go two ways, with the ring or
  against it: the two senses".  The cells one step from a cell along a ring are the two at the
  positions one ahead and one behind, and these are different cells.
* `Register.Strings.no_law_fixes_sense`: "No law fixes which of the two it is, since none depends
  on the direction in which a ring passes through a cell (Postulate 2)".
* `Register.Strings.bit_kept`: "Every string has kept its bit since: an interaction changes its
  sense without making either likelier, and no law favors a sense (Postulate 2)".
* `Register.Strings.unscattered`: "the fraction of strings not yet scattered after `t` such times
  is `e^{−t}`, so after `ln R ≈ 282` of them about one of the `R` strings is still out of
  equilibrium".
-/

namespace Horizon

variable {L : ℕ} (H : Horizon L)

/-- **Every ring carries exactly one string** (Sec. II: "By the definition of a cell, every ring
carries exactly one string: each of its cells holds one bit of it, and those bits form a string of
Postulate 1").  "A cell is a place on a ring, holding one bit of each ring through it" (Sec. II),
so the cells hold one bit for every pair of a cell and a ring through it.  These bits are the
same thing as a family of strings, one for each ring `l`: the bits of the cells of `l` that
belong to `l`.  The two descriptions correspond one to one. -/
def ringStrings :
    ({p : H.Cell × H.Loop // p.1 ∈ H.cells p.2} → Bool) ≃
      (∀ l : H.Loop, {x // x ∈ H.cells l} → Bool) where
  toFun f l x := f ⟨(x.1, l), x.2⟩
  invFun g p := g p.1.2 ⟨p.1.1, p.2⟩
  left_inv f := by
    funext p
    rfl
  right_inv g := by
    funext l x
    rfl

/-- **A ring's string has `L` bits**: one on each of the ring's `L` cells (Postulate 1: "Every
qubit is a string of bits, one on each cell of a ring"; Sec. II's largest ring of `L` cells). -/
theorem card_ring (l : H.Loop) : Fintype.card {x // x ∈ H.cells l} = L := by
  rw [Fintype.card_coe, H.card_cells]

namespace Positions

variable {H} (P : H.Positions)

/-- **A translation along a ring can go two ways** (Sec. II: "The shift (Postulate 1) is a
translation along the ring, and a translation along a ring can go two ways, with the ring or
against it: the two senses").  On a ring of at least four cells, a cell `y` is one step from a
cell `x` along the ring `l` exactly when its position is one ahead of the position of `x` or one
behind it, and the two positions are different. -/
theorem two_senses (hL : 4 ≤ L) (l : H.Loop) (x y : H.Cell) :
    (P.ringDist l x y = 1 ↔ P.pos l y = P.pos l x + 1 ∨ P.pos l y = P.pos l x - 1) ∧
      P.pos l x + 1 ≠ P.pos l x - 1 := by
  have : NeZero L := ⟨by omega⟩
  have hone : ((1 : ℕ) : ZMod L).val = 1 := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hlast : ((L - 1 : ℕ) : ZMod L).val = L - 1 := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hneg : ((L - 1 : ℕ) : ZMod L) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  obtain ⟨d, hd⟩ : ∃ d : ZMod L, P.pos l y - P.pos l x = d := ⟨_, rfl⟩
  have hdval : d.val < L := ZMod.val_lt d
  have h1 : d.val = 1 ↔ d = 1 := by
    constructor
    · intro h
      rw [← ZMod.natCast_zmod_val d, h, Nat.cast_one]
    · intro h
      rw [h, ← Nat.cast_one, hone]
  have h2 : d.val = L - 1 ↔ d = -1 := by
    constructor
    · intro h
      rw [← ZMod.natCast_zmod_val d, h, hneg]
    · intro h
      rw [h, ← hneg, hlast]
  have e1 : P.pos l y = P.pos l x + 1 ↔ d = 1 := by
    rw [← hd]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      rw [← h]
      ring
  have e2 : P.pos l y = P.pos l x - 1 ↔ d = -1 := by
    rw [← hd]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      have : P.pos l y = P.pos l x + (P.pos l y - P.pos l x) := by ring
      rw [this, h]
      ring
  refine ⟨?_, ?_⟩
  · rw [e1, e2, ← h1, ← h2]
    unfold ringDist offset
    rw [hd]
    omega
  · intro h
    have h' : (1 : ZMod L) = -1 := by
      have := congrArg (fun z => z - P.pos l x) h
      simpa using this
    have hv : (1 : ZMod L).val = (-1 : ZMod L).val := by rw [← h']
    rw [← Nat.cast_one, hone, Nat.cast_one, ← hneg, hlast] at hv
    omega

end Positions

end Horizon

namespace Register
namespace Strings

/-- **The shift gives the string after `k` ticks in closed form** (Postulate 1: "The shift moves
every bit of a string one cell along its ring per tick").  `bits k x` is the bit on the cell
numbered `x` at the tick `k` of a free string of the sense `σ`, and `h` is the premise
`Sources.P1.shift` in its words: the bit on `x` at one tick is on the next cell in the string's
sense at the next.  Then the string at the tick `k` is `after σ (bits 0) k`, the string at the
tick `0` carried `k` cells on. -/
theorem after_of_shift {L : ℕ} (σ : Bool) (bits : ℕ → ZMod L → Bool)
    (h : ∀ (k : ℕ) (x : ZMod L), bits (k + 1) (x + step σ) = bits k x) :
    ∀ k, bits k = after σ (bits 0) k := by
  intro k
  induction k with
  | zero =>
    funext x
    simp [after]
  | succ k ih =>
    funext x
    have h1 := h k (x - step σ)
    rw [sub_add_cancel] at h1
    rw [h1, ih]
    show bits 0 (x - step σ - k • step σ) = bits 0 (x - (k + 1) • step σ)
    rw [sub_sub, add_smul, one_smul, add_comm (step σ)]

/-- **The bits move**, in the closed form of the shift (`after`, which `after_of_shift` derives
from the premise `Sources.P1.shift`).  For a string `b` of either sense `σ`, after `k` ticks the
bit that sat on the cell numbered `p` sits on the cell numbered `p + k • step σ`, the first part.
`j` ticks and then `k` ticks are `j + k` ticks, the second part, and one lap of `L` ticks returns
the string, the third part.  After `k` ticks with `0 < k < L` no bit sits where it sat, the fourth
part, arithmetic on the places: a cell then holds a bit that came from another cell. -/
theorem bits_move {L : ℕ} (σ : Bool) (b : ZMod L → Bool) (p : ZMod L) (j k : ℕ) :
    after σ b k (p + k • step σ) = b p ∧
      after σ (after σ b j) k = after σ b (j + k) ∧
      after σ b L = b ∧
      (0 < k → k < L → p + k • step σ ≠ p) := by
  refine ⟨?_, ?_, ?_, fun hk hkL h => ?_⟩
  · show b (p + k • step σ - k • step σ) = b p
    rw [add_sub_cancel_right]
  · funext x
    show b (x - k • step σ - j • step σ) = b (x - (j + k) • step σ)
    rw [sub_sub, add_smul, add_comm (j • step σ)]
  · funext x
    show b (x - L • step σ) = b x
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, sub_zero]
  · have h0 : (k : ZMod L) * step σ = 0 := by
      rw [← nsmul_eq_mul]
      simpa using h
    have h1 : (k : ZMod L) = 0 := by
      have := congrArg (· * step σ) h0
      simpa [mul_assoc, step_mul_self] using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd hk h1) (not_le.2 hkL)

/-- the cell `x` holds at the tick `k` the bit of `p` for every string exactly when the shift has
carried the bit of `p` to `x` -/
lemma holds_iff {L : ℕ} (σ : Bool) (x p : ZMod L) (k : ℕ) :
    (∀ b : ZMod L → Bool, after σ b k x = b p) ↔ p + k • step σ = x := by
  constructor
  · intro h
    have := h (fun q => decide (q = p))
    simp only [after, decide_eq_decide] at this
    have h2 : x - k • step σ = p := by simpa using this
    rw [← h2, sub_add_cancel]
  · intro h b
    show b (x - k • step σ) = b p
    rw [← h, add_sub_cancel_right]

/-- **In one lap a cell meets every bit of the string exactly once** (Sec. IV.A: "The share is
present at every cell over a lap: a reading at a cell returns the string's bit there, and in one
lap the shift brings each of its `L` bits to the cell once (Postulate 1).").  For the cell numbered
`x`, a string of either sense `σ` and every place `p`, exactly one tick `k < L` of a lap has the
cell `x` hold the bit that sat on `p`, whatever the string's bits (`after σ b k x = b p` for every
`b`).  So the ticks of a lap and the string's `L` places correspond one to one at every cell. -/
theorem cell_meets_each_bit {L : ℕ} [NeZero L] (σ : Bool) (x p : ZMod L) :
    ∃! k : ℕ, k < L ∧ ∀ b : ZMod L → Bool, after σ b k x = b p := by
  have hs : ∀ k : ℕ, p + k • step σ = x ↔ ((k : ZMod L) = step σ * (x - p)) := by
    intro k
    rw [nsmul_eq_mul]
    constructor
    · intro h
      rw [← h]
      ring_nf
      rw [sq, step_mul_self, one_mul]
    · intro h
      rw [h, mul_assoc, mul_comm (x - p), ← mul_assoc, step_mul_self, one_mul]
      ring
  refine ⟨(step σ * (x - p)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · rw [holds_iff, hs, ZMod.natCast_zmod_val]
  · rintro k ⟨hk, h⟩
    rw [holds_iff, hs] at h
    rw [← h, ZMod.val_natCast_of_lt hk]

open Finset in
/-- the ticks of a lap that meet each position once count each position once (counting) -/
lemma lap_count {L : ℕ} [NeZero L] (b : ZMod L → Bool) (g : ℕ → ZMod L)
    (hg : ∀ p, ∃! k : ℕ, k < L ∧ g k = p) :
    ((range L).filter (fun k => b (g k) = true)).card
      = (univ.filter (fun p => b p = true)).card := by
  apply Finset.card_bij (fun k _ => g k)
  · intro k hk
    simp only [mem_filter, mem_range, mem_univ, true_and] at hk ⊢
    exact hk.2
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [mem_filter, mem_range] at hk₁ hk₂
    obtain ⟨k, -, hu⟩ := hg (g k₁)
    exact (hu k₁ ⟨hk₁.1, rfl⟩).trans (hu k₂ ⟨hk₂.1, h.symm⟩).symm
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨k, ⟨hk, hgk⟩, -⟩ := hg p
    refine ⟨k, ?_, hgk⟩
    simp only [mem_filter, mem_range]
    exact ⟨hk, by rw [hgk]; exact hp⟩

open Finset in
/-- exactly one tick of a lap with a property counts once (counting) -/
lemma lap_once {L : ℕ} (P : ℕ → Prop) [DecidablePred P] (h : ∃! k : ℕ, k < L ∧ P k) :
    ((range L).filter P).card = 1 := by
  obtain ⟨k₀, hk₀, hu⟩ := h
  rw [Finset.card_eq_one]
  refine ⟨k₀, ?_⟩
  ext k
  simp only [mem_filter, mem_range, mem_singleton]
  exact ⟨fun hk => hu k hk, fun h => h ▸ hk₀⟩

open Finset in
/-- **A reading at one cell presents the probability `m/L`** (Postulate 1: "The bits are the
possible outcomes of one measurement of the qubit", and "The shift moves every bit of a string one
cell along its ring per tick"; Sec. IV.A: "The share is present at every cell over a lap: a
reading at a cell returns the string's bit there, and in one lap the shift brings each of its `L`
bits to the cell once (Postulate 1).").  A reading at the cell numbered `x` at the tick `k` returns
the
bit that the cell holds then, `after σ b k x`.  By `cell_meets_each_bit` the ticks of a lap meet
the string's places one to one, so the number of the lap's ticks at which `x` holds a `1` is the
number of the string's 1s, at every cell and for either sense, the first part.  With `m` that
number, the frequency of the outcome `1` at one cell over a lap is `m/L`, the second part.  The
bit that sat on a given place `p` is on `x` at one tick of the lap (`bits_move`), so the frequency
with which the reading at `x` returns it is `1/L`, the third part. -/
theorem cell_frequency {L : ℕ} [NeZero L] (σ : Bool) (b : ZMod L → Bool) (x : ZMod L) :
    ((range L).filter (fun k : ℕ => after σ b k x = true)).card
        = (univ.filter (fun q => b q = true)).card ∧
      (∀ m : ℕ, (univ.filter (fun q => b q = true)).card = m →
        (((range L).filter (fun k : ℕ => after σ b k x = true)).card : ℝ) / L = m / L) ∧
      ∀ p : ZMod L,
        (((range L).filter (fun k : ℕ => p + k • step σ = x)).card : ℝ) / L = 1 / L := by
  have hg : ∀ p : ZMod L, ∃! k : ℕ, k < L ∧ x - k • step σ = p := by
    intro p
    obtain ⟨k, ⟨hk, h⟩, hu⟩ := cell_meets_each_bit σ x p
    have e : ∀ k : ℕ, (∀ b : ZMod L → Bool, after σ b k x = b p) ↔ x - k • step σ = p := by
      intro k
      rw [holds_iff]
      constructor
      · intro h
        rw [← h, add_sub_cancel_right]
      · intro h
        rw [← h, sub_add_cancel]
    exact ⟨k, ⟨hk, (e k).1 h⟩, fun k' hk' => hu k' ⟨hk'.1, (e k').2 hk'.2⟩⟩
  have hcount : ((range L).filter (fun k : ℕ => after σ b k x = true)).card
      = (univ.filter (fun q => b q = true)).card :=
    lap_count b (fun k : ℕ => x - k • step σ) hg
  refine ⟨hcount, fun m hm => by rw [hcount, hm], fun p => ?_⟩
  have h1 : ∃! k : ℕ, k < L ∧ p + k • step σ = x := by
    obtain ⟨k, ⟨hk, h⟩, hu⟩ := hg p
    refine ⟨k, ⟨hk, by rw [← h, sub_add_cancel]⟩, fun k' hk' => hu k' ⟨hk'.1, ?_⟩⟩
    rw [← hk'.2, add_sub_cancel_right]
  rw [lap_once _ h1, Nat.cast_one]

open Finset in
/-- **The number of 1s is the same at every tick** (Sec. II: "A string is free between interactions
(below): nothing but the shift happens to its bits (Postulate 1)."): the string after `k` ticks,
`after σ b k`, has as many 1s as the string `b`, since the shift carries every cell's bit to one
other cell. -/
theorem count_after {L : ℕ} [NeZero L] (σ : Bool) (b : ZMod L → Bool) (k : ℕ) :
    (univ.filter (fun x => after σ b k x = true)).card
      = (univ.filter (fun x => b x = true)).card := by
  apply Finset.card_bij (fun x _ => x - k • step σ)
  · intro x hx
    simpa [after] using hx
  · intro x _ y _ h
    exact sub_left_injective h
  · intro y hy
    refine ⟨y + k • step σ, ?_, by simp⟩
    simpa [after] using hy

/-- **No law marks a cell of a ring as its first** (Sec. II: "Every law is the same at every cell
and on every ring through it (Postulate 2), so one that marked a cell of a ring as its first would
mark them all: no law gives a ring a first cell.").  `f x l` is what a law gives at the cell `x` of
the ring `l`, here a value
in `ZMod L`.  The law obeys
Postulate 2's clause that no cell differs from another (`hsym`) and its clause on directions
(`hdir`), and no other premise is taken; `P.pos` is a numbering of the rings' cells (the structure
`Positions`).  Then the law gives every two cells of a ring the same value (`Symmetry.laws_same`),
so whatever it marks at one cell of a ring it marks at every cell of it: it marks no cell as the
first, the first part.  The second part excludes a law that gives at every cell a place `p` counted
from that same cell: if it gave `p − P.pos l x` at the cell `x` and `p − P.pos l y` at the cell `y`
of the ring `l`, then `x = y` (`Positions.pos_inj`).  For two different cells the two values cannot
both hold, the third part.  A place counted from one first cell, the same at every cell, is not
excluded by these parts; `no_count_from_cell` proves that a law reads the same at every place so
counted, wherever the first cell is put.  A numbering of the cells of a ring is a choice, and no
law fixes where it starts (`numbering_start`). -/
theorem no_first_cell {L : ℕ} {H : Horizon L} (P : H.Positions) (f : H.Cell → H.Loop → ZMod L)
    (hsym : ∀ x y : H.Cell, ∃ s : H.Symmetry, s.cellMap x = y ∧
      ∀ l, ∀ z ∈ H.cells l, f (s.cellMap z) (s.loopMap l) = f z l)
    (hdir : ∀ x l l', x ∈ H.cells l → x ∈ H.cells l' → f x l = f x l')
    (l : H.Loop) (x y : H.Cell) (hx : x ∈ H.cells l) (hy : y ∈ H.cells l) :
    (∀ mark : ZMod L → Prop, mark (f x l) ↔ mark (f y l)) ∧
      (∀ p : ZMod L, f x l = p - P.pos l x → f y l = p - P.pos l y → x = y) ∧
      (x ≠ y → ∀ p : ZMod L, ¬ (f x l = p - P.pos l x ∧ f y l = p - P.pos l y)) := by
  have h := Symmetry.laws_same f hsym hdir l x hx l y hy
  have hpos : ∀ p : ZMod L, f x l = p - P.pos l x → f y l = p - P.pos l y → x = y := by
    intro p hfx hfy
    rw [hfx, hfy] at h
    exact P.pos_inj l x y hx hy (sub_right_injective h)
  exact ⟨fun mark => by rw [h], hpos, fun hne p hp => hne (hpos p hp.1 hp.2)⟩

/-- **No law counts a place from a first cell of a ring** (Sec. II: "Every law is the same at every
cell and on every ring through it (Postulate 2), so one that marked a cell of a ring as its first
would mark them all: no law gives a ring a first cell.").  `o l` is a cell chosen as the first of
each ring `l`, anywhere, and
`F a` is what a law reads of a place `a` counted from it: at the cell
`x` of the ring `l` the law gives `F (P.pos l x − P.pos l (o l))`.  If that law obeys Postulate 2's
clause that no cell differs from another (`hsym`) and its clause on directions (`hdir`), in the
form that `Symmetry.laws_same` takes, then `F a = F b` for all places `a` and `b`.  Whatever a law
reads of a place counted from a first cell, it reads the same at every place, wherever the first
cell is put.  `P.pos` is any numbering of the rings' cells, so a law that read a string's place
counted from a cell of its ring would read one value for every place, and no law fixes where a
numbering starts.  No other premise is taken. -/
theorem no_count_from_cell {L : ℕ} [NeZero L] {H : Horizon L} {V : Type*} (P : H.Positions)
    (o : H.Loop → H.Cell) (F : ZMod L → V)
    (hsym : ∀ x y : H.Cell, ∃ s : H.Symmetry, s.cellMap x = y ∧
      ∀ l, ∀ z ∈ H.cells l,
        F (P.pos (s.loopMap l) (s.cellMap z) - P.pos (s.loopMap l) (o (s.loopMap l)))
          = F (P.pos l z - P.pos l (o l)))
    (hdir : ∀ x l l', x ∈ H.cells l → x ∈ H.cells l' →
      F (P.pos l x - P.pos l (o l)) = F (P.pos l' x - P.pos l' (o l')))
    (a b : ZMod L) : F a = F b := by
  obtain ⟨l⟩ := H.exists_ring
  have hsurj : ∀ c : ZMod L, ∃ x ∈ H.cells l, P.pos l x = c := by
    intro c
    have hinj : Set.InjOn (P.pos l) (H.cells l : Set H.Cell) :=
      fun x hx y hy h => P.pos_inj l x y hx hy h
    have himg : (H.cells l).image (P.pos l) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, H.card_cells l, ZMod.card]
    have : c ∈ (H.cells l).image (P.pos l) := by
      rw [himg]
      exact Finset.mem_univ c
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
    exact ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hxa⟩ := hsurj (a + P.pos l (o l))
  obtain ⟨y, hy, hyb⟩ := hsurj (b + P.pos l (o l))
  have h := Symmetry.laws_same (fun z l => F (P.pos l z - P.pos l (o l))) hsym hdir l x hx l y hy
  simp only [hxa, hyb, add_sub_cancel_right] at h
  exact h

/-- **Where a numbering of the cells starts is a choice.**  `Horizon.Positions` carries the order of
every ring's cells as a numbering: the cell numbered `z + 1` follows the cell numbered `z`.  No law
fixes where a ring's numbering starts (`no_count_from_cell`).  Starting the numbering of one ring
`l` `c` places further on, so that the cell numbered `c` is now numbered `0`, with every other ring
numbered as before, gives another numbering `P'`, with the same order, the first two parts.  For a
string on `l` and a string on another ring against which
its position is counted, of any senses, the difference of their own counts, the form in which the
files state a position against another string, each along its own sense, whose value is the `n` of
`Qubit.stringState`, changes by the constant `−own σ c`, which is `−c` or `c`, the third part.  In
the new numbering the shift leaves the difference as it is, as in every numbering (`own_count`),
the fourth part.  The statement does not say that every numbering of one order arises so. -/
theorem numbering_start {L : ℕ} {H : Horizon L} (P : H.Positions) (l : H.Loop) (c : ZMod L) :
    ∃ P' : H.Positions, (∀ x, P'.pos l x = P.pos l x - c) ∧
      (∀ l', l' ≠ l → ∀ x, P'.pos l' x = P.pos l' x) ∧
      (∀ (σ σ' : Bool) (l' : H.Loop), l' ≠ l → ∀ x y : H.Cell,
        own σ (P'.pos l x) - own σ' (P'.pos l' y)
          = own σ (P.pos l x) - own σ' (P.pos l' y) - own σ c ∧
        (own σ c = c ∨ own σ c = -c)) ∧
      ∀ (σ σ' : Bool) (l' : H.Loop) (x y : H.Cell) (k : ℕ),
        own σ (P'.pos l x + k • step σ) - own σ' (P'.pos l' y + k • step σ')
          = own σ (P'.pos l x) - own σ' (P'.pos l' y) := by
  refine ⟨{ pos := fun l' x => if l' = l then P.pos l' x - c else P.pos l' x,
            pos_inj := ?_, pos_opp := ?_ }, fun x => by simp, fun l' hl x => by simp [hl], ?_,
    fun σ σ' l' x y k => (own_count σ σ' (fun _ => true) _ _ 0 k).2.1⟩
  · intro l' x y hx hy h
    by_cases hl : l' = l
    · simp only [hl, ite_true] at h
      exact P.pos_inj _ x y (hl ▸ hx) (hl ▸ hy) (sub_left_injective h)
    · simp only [hl, ite_false] at h
      exact P.pos_inj l' x y hx hy h
  · intro l' x hx
    by_cases hl : l' = l
    · simp only [hl, ite_true]
      rw [P.pos_opp _ x (hl ▸ hx)]
      ring
    · simp only [hl, ite_false]
      exact P.pos_opp l' x hx
  · intro σ σ' l' hl x y
    simp only [ite_true, hl, ite_false]
    refine ⟨by unfold own; ring, ?_⟩
    cases σ <;> simp [own, step]

/-- **No law fixes the sense** (Sec. II: "No law fixes which of the two it is, since none depends on
the direction in which a ring passes through a cell (Postulate 2)").  `State` is the type of the
strings
that a law speaks of, each with its bits, its place and its sense; `obeys σ` says that the string
`σ` obeys the law, `sense σ` is its sense, and `rev σ` is the same string described with the
direction of its ring reversed, which has the other sense (`hrev`).  The law does not depend on the
direction: it says of the reversed string what it says of the string (`hdir`, Postulate 2).  Then
under a law that some string obeys, strings of either sense obey it: the law does not fix the
sense, which takes both of its two values. -/
theorem no_law_fixes_sense {State : Type*} (obeys : State → Prop) (sense : State → Bool)
    (rev : State → State) (hrev : ∀ σ, sense (rev σ) = !sense σ)
    (hdir : ∀ σ, obeys (rev σ) = obeys σ) (σ₀ : State) (h₀ : obeys σ₀)
    (v : Bool) : ∃ σ, obeys σ ∧ sense σ = v := by
  by_cases h : sense σ₀ = v
  · exact ⟨σ₀, h₀, h⟩
  · refine ⟨rev σ₀, by rw [hdir σ₀]; exact h₀, ?_⟩
    rw [hrev]
    cases hs : sense σ₀ <;> cases v <;> simp_all

/-- **A string keeps its bit** (Sec. II: "Every string has kept its bit since: an interaction
changes its sense without making either likelier, and no law favors a sense (Postulate 2)").
`p s` is the probability of the sense `s` before an interaction, and `flip s` the probability that
the interaction changes the sense `s`, the same for the two senses (`hflip`).  A string whose two
senses are equally likely (`hp`) then has them equally likely after the interaction: it still
holds one bit. -/
theorem bit_kept (p flip : Bool → ℝ) (hp : p true = 1 / 2 ∧ p false = 1 / 2)
    (hflip : flip true = flip false) :
    p true * (1 - flip true) + p false * flip false = 1 / 2 ∧
      p false * (1 - flip false) + p true * flip true = 1 / 2 := by
  obtain ⟨h1, h2⟩ := hp
  rw [h1, h2, hflip]
  constructor <;> ring

/-- **The strings not yet scattered** (Sec. II: "the fraction of strings not yet scattered after
`t` such times is `e^{−t}`, so after `ln R ≈ 282` of them about one of the `R` strings is still
out of equilibrium").  `f t` is the fraction of the strings not yet scattered after `t` scattering
times.  Scattering at the rate of one per scattering time takes from it at the rate `f` itself,
`f′ = −f`, from `f(0) = 1`, so `f(t) = e^{−t}`, the first part.  Of `R` strings one is then left
at `t = ln R`, `R e^{−ln R} = 1`, the second part, and fewer than one, `R e^{−t} < 1`, exactly
when `t > ln R`, the third part.  The paper's `ln R ≈ 282` is a rounded value, so it says that
about one string is left. -/
theorem unscattered (f : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (-f t) t) (h0 : f 0 = 1) :
    (∀ t, f t = Real.exp (-t)) ∧
      (∀ R : ℝ, 0 < R → R * f (Real.log R) = 1) ∧
      ∀ R t : ℝ, 0 < R → (R * f t < 1 ↔ Real.log R < t) := by
  have hg : ∀ t, HasDerivAt (fun t => f t * Real.exp t) 0 t := by
    intro t
    have h := (hf t).mul (Real.hasDerivAt_exp t)
    have h0' : -f t * Real.exp t + f t * Real.exp t = 0 := by ring
    rwa [h0'] at h
  have hft : ∀ t, f t = Real.exp (-t) := by
    intro t
    have hd : Differentiable ℝ (fun t => f t * Real.exp t) := fun t => (hg t).differentiableAt
    have h := is_const_of_deriv_eq_zero hd (fun x => (hg x).deriv) t 0
    have h1 : f t * Real.exp t = 1 := by simpa [h0] using h
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left h1
  refine ⟨hft, fun R hR => ?_, fun R t hR => ?_⟩
  · rw [hft, Real.exp_neg, Real.exp_log hR]
    exact mul_inv_cancel₀ hR.ne'
  rw [hft t]
  have hRe : R * Real.exp (-t) = Real.exp (Real.log R - t) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hR]
  rw [hRe, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

end Strings
end Register
