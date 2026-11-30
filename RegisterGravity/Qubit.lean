import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The qubit of a free string and its tick (Secs. II and IV.E)

Postulate 1 makes quantum mechanics granular: a string is one qubit, and its state is given up to a
global phase.  This file holds the small part of the quantum mechanics of one qubit that the paper
uses, so that the steps below are theorems and not premises argued in words.  What it takes of
quantum mechanics is in the words of the postulates and of Sec. II's definitions: a state is a
linear combination of outcomes of its qubits (Postulate 1), so a qubit's states are the vectors
over its two outcomes and a tick is a linear map on them (`Vec`, `Op`); the bits are the possible
outcomes of one measurement, so the probability of an outcome is its share of the bits
(Postulate 1; with Eqs. (qubit) and (raqm), `stringState`); and the factor of the tick of a string
of energy `E` is `e^{−iEt_c/ℏ}`, by Sec. II's definition of energy (`Sources.P1.string_energies`,
a premise of `Main.string_energy`, not a definition of this file).

**The two outcomes and a string's state** (Postulate 1).  The bits are the possible outcomes of one
measurement of the qubit, so `e₁` is the outcome `1`, the string of all 1s, and `e₂` the outcome
`−1`, the string of all −1s.  A string with `m` 1s and the position `n` against another string is
the state `stringState L m n`, Eq. (qubit): `m/L` is the probability of the outcome `1`
(`share_stringState`, Eq. (raqm)), and the position is the qubit's phase, the relative phase of the
two outcomes.  By a string's position the paper means its position against other strings, each
taken along its own sense (Sec. II).  The files state that position as the difference of two own
counts, `Strings.own σ p − Strings.own σ' q`: the string sits at the place `p` of a numbering of its
ring's cells and has the sense `σ`, and the string against which its position is counted sits at
`q` and has the sense `σ'`.  A numbering of the cells of a ring is a choice: no law fixes where it
starts (`Main.no_count_from_cell`), starting it elsewhere changes `n` by a constant
(`Main.numbering_start`), and in every numbering the shift leaves `n` as it is
(`Strings.state_in_step`).  The definitions of the step, the own count and the string after `k`
ticks stand here, before the tick, which speaks of them (`Strings.step`, `Strings.own`,
`Strings.after`, `Strings.own_count`, `Strings.state_in_step`).

**The free tick** (Sec. II): "A string is free between interactions (below): nothing but the shift
happens to its bits (Postulate 1).  So a free tick leaves the string as it is, whatever its state,
up to its global phase: it multiplies the state by a factor.  The tick is linear, since a state is a
linear combination of outcomes (Postulate 1), and a linear map that multiplies the two outcomes and
a superposition of them each by a factor multiplies them by the same one.  A string's free tick
therefore multiplies every state of the string by one factor.  Taking the ring the other way turns
a string of one sense into a string of the other, with the same position along its own sense, and
no law depends on that direction (Postulate 2), so the factor is the same in either sense."

* `Tick`: the free tick of a string of either sense, a linear map `U σ` on the states of its qubit
  for each sense `σ`, with two fields.  `hfree` is Postulate 1's tick clause for a free string: the
  tick takes the string's state to a factor of modulus one, the global phase, times the state of
  the string that the shift has moved one cell, the string against which its position is counted
  moved one cell too.  `hdir` is Postulate 2's clause on directions, read for the direction given
  to the ring: the string's tick is the same map in either sense.
* `Strings.own_reverse`: taking the ring the other way turns a string of one sense into a string
  of the other, and a place counted along a string's own sense is the same number in both
  descriptions; so a string's state is the same in both, and since no law depends on that
  direction (Postulate 2), the string's tick is the same map in either sense (`hdir`).  The
  factor of a string's tick is a quantity of the string, not a law: it is one for all the states
  of the string and for either sense, and it differs from string to string with the mass a string
  holds (Sec. IV.E).
* `Tick.keeps`: the state of the moved string is the state before (`Strings.state_in_step`), so the
  tick multiplies each state of a string by a factor of modulus one: "So a free tick leaves the
  string as it is, whatever its state, up to its global phase: it multiplies the state by a
  factor."
* `Tick.one_factor`, `Tick.same_factor`: the tick of either sense multiplies every state by one
  factor, by linearity: the string of all 1s, the string of all −1s and a string with one 1, a
  superposition of the two outcomes, are each multiplied by a factor, so the map is diagonal in the
  outcomes (`eq_diagonal_of_keeps`) with one entry.  With `hdir` the factor is the same in either
  sense.  Both need `2 ≤ L`, so that a string with `0 < m < L` exists.  `Main.free_tick_factor`
  states the step to one energy: the energy of either sense is the energy of that one factor.
* `Tick.factor`, `Tick.factor_spec`, `Tick.norm_factor`, `Tick.eq_smul_one`, `Tick.factor_eq`: the
  factor of the tick of the sense `σ`, read off the matrix without a choice; it is the factor on
  every state, a phase, the tick is that factor times the identity, so no free tick changes the
  relative phase, and it is the same in either sense.
* `Tick.energy`, `Tick.energy_eq`: Sec. II defines the energy of a state by the factor of its tick,
  so the energy of the string in the sense `σ` is a function `En` of the factor, and the two senses
  have one energy, whatever `En` is.
* `Tick.ofPhase`: the tick of factor `e^{−iθ}` on every state, in either sense, meets both fields,
  so the free tick of a string of any energy exists (`Reg.string_tick` gives the factor of a string
  of energy `k_BT_dS`, `e^{−i/L}`, from Sec. II's definition of energy).
-/

open Matrix

namespace Register.Qubit

/-! ### The qubit's space, its two outcomes, and a string's state -/

/-- a vector of the qubit's two-dimensional space -/
abbrev Vec := Fin 2 → ℂ
/-- an operator on it -/
abbrev Op := Matrix (Fin 2) (Fin 2) ℂ

/-- the basis state of the outcome `1`: the string of all 1s -/
def e₁ : Vec := ![1, 0]
/-- the basis state of the outcome `-1`: the string of all −1s -/
def e₂ : Vec := ![0, 1]

/-- **A map that keeps both outcomes up to a factor is diagonal in them** (linear algebra): its
columns are its values on `e₁` and `e₂`. -/
theorem eq_diagonal_of_keeps (T : Op) (c₁ c₂ : ℂ) (h₁ : T *ᵥ e₁ = c₁ • e₁)
    (h₂ : T *ᵥ e₂ = c₂ • e₂) : T = Matrix.diagonal ![c₁, c₂] := by
  have a0 := congrFun h₁ 0
  have a1 := congrFun h₁ 1
  have b0 := congrFun h₂ 0
  have b1 := congrFun h₂ 1
  simp [e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, a0, a1, b0, b1]

/-- a map with one factor on both outcomes is that factor times the identity
(`eq_diagonal_of_keeps`) -/
theorem eq_smul_one_of_keeps (T : Op) (c : ℂ) (h₁ : T *ᵥ e₁ = c • e₁) (h₂ : T *ᵥ e₂ = c • e₂) :
    T = c • (1 : Op) := by
  rw [eq_diagonal_of_keeps T c c h₁ h₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- **The state of a string with `m` ones and the relative phase `2πn/L`**, Eq. (qubit) of the paper
(a unit vector for `m ≤ L`): the probability of the outcome `1` is its share of the bits, `m/L`
(Postulate 1: the bits are the possible outcomes of one measurement of the qubit), the amplitude of
an outcome is the square root of its probability (Eq. (qubit)), and the string's cyclic position is
the qubit's phase, `2πn/L`, the relative phase of the two outcomes (Postulate 1; Eq. (raqm)).  By a
string's position the paper means its position against other strings, each taken along its own
sense (Sec. II), and it does not say how that position is counted.  The files state it as the
difference of two own counts: for the string on the cell numbered `p`, of the sense `σ`, and the
string against which its position is counted on the cell numbered `q`, of the sense `σ'`, `n` is
`(Strings.own σ p − Strings.own σ' q).val`.  A numbering of the cells of a ring is a choice: no law
fixes where it starts (`Main.no_count_from_cell`), starting it elsewhere changes `n` by a constant
(`Main.numbering_start`), and in every numbering the shift leaves `n` as it is
(`Strings.state_in_step`).  `n` is not the place of the string's bits on the cells, which changes at
every tick (`Main.bits_move`).  Every state is a linear combination of the outcomes (Postulate 1),
here of `e₁` and `e₂`. -/
noncomputable def stringState (L m n : ℕ) : Vec :=
  ![(Real.sqrt (m / L) : ℂ),
    Complex.exp (2 * Real.pi * Complex.I * n / L) * (Real.sqrt (1 - m / L) : ℂ)]

/-- the projector `|v⟩⟨v|` onto a state, the density matrix of the pure state `v` -/
noncomputable def proj (v : Vec) : Op := Matrix.vecMulVec v (star v)

/-- the probability of the outcome `v`, a unit vector, in the state `ρ`: `⟨v, ρ v⟩`, the square of
the outcome's amplitude for a pure state.  For a string's state (`stringState`) the probability of
the outcome `1` is the string's share of the bits (`share_stringState`), as Postulate 1 says with
Eq. (raqm). -/
noncomputable def bornProb (ρ : Op) (v : Vec) : ℝ := (star v ⬝ᵥ ρ *ᵥ v).re

/-- the Born probability of `e₁` in a pure state is the squared modulus of its first amplitude -/
theorem bornProb_proj (v : Vec) : bornProb (proj v) e₁ = Complex.normSq (v 0) := by
  unfold bornProb proj
  simp [e₁, mulVec, dotProduct, Fin.sum_univ_two, vecMulVec, Complex.normSq_apply]

/-- **The probability of the outcome `1` in a string's state is its share of the bits**, `m/L`
(Postulate 1 with Eq. (raqm)): the square of the amplitude is the share it is the square root of,
whatever the string's position `n` (`stringState`). -/
theorem share_stringState (L m n : ℕ) : bornProb (proj (stringState L m n)) e₁ = m / L := by
  rw [bornProb_proj]
  simp only [stringState, Matrix.cons_val_zero]
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]

/-- the string of all 1s, `m = L`, is the outcome `1`, whatever its position -/
lemma stringState_all {L : ℕ} (hL : L ≠ 0) (n : ℕ) : stringState L L n = e₁ := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  funext i
  fin_cases i <;> simp [stringState, e₁, div_self h]

/-- the string of all −1s, `m = 0`, at the position `0`, is the outcome `−1` -/
lemma stringState_none (L : ℕ) : stringState L 0 0 = e₂ := by
  funext i
  fin_cases i <;> simp [stringState, e₂]

/-- a string with one 1 on a ring of at least two cells is a superposition of the two outcomes:
both its amplitudes are not zero -/
lemma stringState_one_ne {L : ℕ} (hL : 2 ≤ L) (n : ℕ) :
    stringState L 1 n 0 ≠ 0 ∧ stringState L 1 n 1 ≠ 0 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) / L < 1 := by
    rw [div_lt_one hL0]
    exact_mod_cast (show 1 < L by omega)
  constructor
  · simp only [stringState, Matrix.cons_val_zero, Nat.cast_one]
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (div_pos one_pos hL0)).ne'
  · simp only [stringState, Matrix.cons_val_one, Nat.cast_one]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by linarith)).ne'

end Register.Qubit

namespace Register.Strings

/-! ### The sense, the own count and the string after `k` ticks -/

/-- **The sense of a string against a numbering of its ring's cells, as one step** (Postulate 1:
"The shift moves every bit of a string one cell along its ring per tick"; Sec. II's two senses).
`σ = true` for a string that turns with the numbering `Horizon.Positions.pos` of its ring's cells
and `σ = false` for one that turns against it.  One tick carries a bit from the cell numbered `p`
to the cell numbered `p + step σ`: `+1` with the numbering and `−1` against it. -/
def step {L : ℕ} (σ : Bool) : ZMod L := if σ then 1 else -1

/-- **The string after `k` ticks**, the closed form of the shift (`after_of_shift` derives it from
the premise `Sources.P1.shift`).  `b p` is the bit on the cell numbered `p` at the tick `0`, and
`after σ b k x` is the bit on the cell numbered `x` after `k` ticks of the shift, for a string of
the sense `σ`: the bit that sat `k` steps back, `b (x − k • step σ)`. -/
def after {L : ℕ} (σ : Bool) (b : ZMod L → Bool) (k : ℕ) : ZMod L → Bool :=
  fun x => b (x - k • step σ)

/-- **A place counted along a string's own sense.**  `own σ p` is the place numbered `p`, counted
along the sense `σ` of the string: `p` for a string that turns with the numbering, `−p` for one
that turns against it. -/
def own {L : ℕ} (σ : Bool) (p : ZMod L) : ZMod L := step σ * p

/-- a step taken twice in one sense and undone is no step: the step squares to one -/
lemma step_mul_self {L : ℕ} (σ : Bool) : (step σ : ZMod L) * step σ = 1 := by
  cases σ <;> simp [step]

/-- **Every string moves one place on per tick in its own count** (arithmetic on the places).  A
place counted along a string's own sense (`own`) is its number for a string that turns with the
numbering and minus its number for one that turns against it.  After `k` steps of a string of
either sense the own count of a place has grown by `k`, the first part, since the step squares to
one.  The difference of the own counts of two strings, each along its own sense, is the one
before, for all four combinations of the two senses, the second part.  Read in its own count,
`fun y => b (own σ y)`, a string after `k` ticks is the string before, carried one place on per
tick, `y ↦ b (own σ (y − k))`, the third part. -/
theorem own_count {L : ℕ} (σ σ' : Bool) (b : ZMod L → Bool) (p q y : ZMod L) (k : ℕ) :
    own σ (p + k • step σ) = own σ p + (k : ZMod L) ∧
      own σ (p + k • step σ) - own σ' (q + k • step σ') = own σ p - own σ' q ∧
      after σ b k (own σ y) = b (own σ (y - k)) := by
  have h : ∀ (τ : Bool) (r : ZMod L), own τ (r + k • step τ) = own τ r + (k : ZMod L) := by
    intro τ r
    unfold own
    rw [nsmul_eq_mul, mul_add, mul_comm (k : ZMod L), ← mul_assoc, step_mul_self, one_mul]
  refine ⟨h σ p, by rw [h σ p, h σ' q]; ring, ?_⟩
  show b (step σ * y - k • step σ) = b (step σ * (y - (k : ZMod L)))
  rw [nsmul_eq_mul]
  congr 1
  ring

/-- **The shift leaves a string's state as it is** (Sec. II: "By a string's position we mean its
position against other strings, each taken along its own sense.  The shift moves every string one
cell, so it moves no string against another.").  The string sits at the place `p` of a
numbering of its ring's cells and has the sense `σ`; the string against which its position is
counted sits at `q` and has the sense `σ'`.  Its position is the difference of their own counts,
`n = (own σ p − own σ' q).val` in `Qubit.stringState`.  After `k` steps of both, each in its own
sense, that difference is the one before, for either sense of each (`own_count`), so the state of
the string with `m` 1s is the state before.  This is arithmetic on the places; the premise
`Sources.P1.shift` gives the places after `k` ticks (`Main.state_in_step`), and the field `hfree`
of `Qubit.Tick` takes the state of the moved string.  The numbering is a choice, another numbering
gives another `n` (`numbering_start`), and no law fixes where a numbering starts
(`no_count_from_cell`). -/
theorem state_in_step {L : ℕ} (σ σ' : Bool) (m k : ℕ) (p q : ZMod L) :
    Register.Qubit.stringState L m (own σ (p + k • step σ) - own σ' (q + k • step σ')).val
      = Register.Qubit.stringState L m (own σ p - own σ' q).val := by
  rw [(own_count σ σ' (fun _ => true) p q 0 k).2.1]

/-- reversing a ring's direction reverses the step -/
lemma step_not {L : ℕ} (σ : Bool) : (step (!σ) : ZMod L) = -step σ := by
  cases σ <;> simp [step]

/-- **A place counted along a string's own sense is the same with the ring reversed.**  Reversing
the direction of a ring reverses its numbering, the cell numbered `p` becoming the cell numbered
`−p`, and exchanges the two senses, `σ` becoming `!σ`.  The own count of the place is the same
number in both descriptions, so a string's position against another, and with it its state
(`Qubit.stringState`), is the same in both.  The field `hdir` of `Qubit.Tick` rests on this. -/
theorem own_reverse {L : ℕ} (σ : Bool) (p : ZMod L) : own (!σ) (-p) = own σ p := by
  unfold own
  rw [step_not]
  ring

end Register.Strings

namespace Register.Qubit

/-! ### The free tick -/

/-- **The free tick of a string** (Sec. II), for a string on a ring of `L` cells.  `U σ` is the
tick of a free string of the sense `σ`, a linear map on the states of its qubit (Sec. II: "The tick
is linear, since a state is a linear combination of outcomes (Postulate 1)").  Its two fields are
the two clauses that Sec. II applies to a free string: "A string is free between interactions
(below): nothing but the shift happens to its bits (Postulate 1)", and "Taking the ring the other
way turns a string of one sense into a string of the other, with the same position along its own
sense, and no law depends on that direction (Postulate 2), so the factor is the same in either
sense."  That the tick multiplies each state of a string by a factor is a theorem (`Tick.keeps`),
and so is that it multiplies every state by one factor, the same in either sense
(`Tick.one_factor`, `Tick.same_factor`). -/
structure Tick (L : ℕ) where
  /-- the tick of a free string of the sense `σ`, a linear map on the states of its qubit -/
  U : Bool → Op
  /-- **Postulate 1's tick clause for a free string**: "The shift moves every bit of a string one
  cell along its ring per tick; whatever else a tick does to a string's bits is an interaction."
  For a free string nothing but the shift happens to its bits (Sec. II).  The string has `m` 1s and
  sits at the place `p` of a numbering of its ring's cells; the string against which its position
  is counted has the sense `σ'` and sits at `q` (Sec. II: "By a string's position we mean its
  position against other strings, each taken along its own sense").  The tick takes the
  string's state to a factor of modulus one, the global phase (Sec. II's definition of the global
  phase), times the state of the string that the shift has moved one cell, the other string moved
  one cell too.  The field does not say that the state is kept: `Tick.keeps` derives it. -/
  hfree : ∀ (σ σ' : Bool) (m : ℕ) (p q : ZMod L), m ≤ L → ∃ c : ℂ, ‖c‖ = 1 ∧
    U σ *ᵥ stringState L m (Strings.own σ p - Strings.own σ' q).val
      = c • stringState L m
          (Strings.own σ (p + Strings.step σ) - Strings.own σ' (q + Strings.step σ')).val
  /-- **Postulate 2's clause on directions, for the direction given to the ring**: "No law depends
  on the direction in which a ring passes through a cell."  Sec. II: "Taking the ring the other way
  turns a string of one sense into a string of the other, with the same position along its own
  sense, and no law depends on that direction (Postulate 2), so the factor is the same in either
  sense."  Reversing the direction of the ring exchanges the two senses, and a place counted along
  a string's own sense is the same number in both descriptions (`Strings.own_reverse`), so a
  string's state is the same in both.  So the tick of a string of one sense, described with the
  ring reversed, is the tick of the other sense: the string's tick is the same map in either
  sense.  The field speaks of the tick of one string.  It does not make the ticks of two strings
  equal: the factor of a string's tick is a quantity of the string, not a law, and it differs from
  string to string with the mass a string holds (Sec. IV.E). -/
  hdir : U true = U false

variable {L : ℕ}

/-- **A free tick multiplies each state of a string by a factor** (Sec. II: "So a free tick leaves
the string as it is, whatever its state, up to its global phase: it multiplies the state by a
factor.").  The field `hfree` gives the state of the string that the shift has moved one cell, and
the state of the moved string is the state before (`Strings.state_in_step`). -/
theorem Tick.keeps (T : Tick L) (σ σ' : Bool) (m : ℕ) (p q : ZMod L) (hm : m ≤ L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ T.U σ *ᵥ stringState L m (Strings.own σ p - Strings.own σ' q).val
      = c • stringState L m (Strings.own σ p - Strings.own σ' q).val := by
  obtain ⟨c, hc, h⟩ := T.hfree σ σ' m p q hm
  have hs := Strings.state_in_step σ σ' m 1 p q
  rw [one_nsmul, one_nsmul] at hs
  exact ⟨c, hc, by rw [h, hs]⟩

/-- **The tick of either sense multiplies every state by one factor, of modulus one** (Sec. II:
"The tick is linear, since a state is a linear combination of outcomes (Postulate 1), and a linear
map that multiplies the two outcomes and a superposition of them each by a factor multiplies them
by the same one.").  The string of all 1s (`m = L`) is the outcome `1`, the string of all −1s at the
position `0` (`m = 0`) is the outcome `−1`, and a string with one 1 is a superposition of the two;
`Tick.keeps` multiplies each by a factor.  So the map is diagonal in the outcomes
(`eq_diagonal_of_keeps`), and the superposition makes its two entries one.  `2 ≤ L` enters here: on
a ring of one cell no string is a superposition of the two outcomes. -/
theorem Tick.one_factor (T : Tick L) (hL : 2 ≤ L) (σ : Bool) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : Vec, T.U σ *ᵥ v = c • v := by
  have h0 : (Strings.own σ (0 : ZMod L) - Strings.own σ 0).val = 0 := by simp
  obtain ⟨c₁, hc₁, h₁⟩ := T.keeps σ σ L 0 0 le_rfl
  obtain ⟨c₂, -, h₂⟩ := T.keeps σ σ 0 0 0 (Nat.zero_le _)
  obtain ⟨c₃, -, h₃⟩ := T.keeps σ σ 1 0 0 (by omega)
  rw [h0, stringState_all (by omega)] at h₁
  rw [h0, stringState_none] at h₂
  rw [h0] at h₃
  have hd := eq_diagonal_of_keeps (T.U σ) c₁ c₂ h₁ h₂
  obtain ⟨hs0, hs1⟩ := stringState_one_ne hL 0
  have a0 := congrFun h₃ 0
  have a1 := congrFun h₃ 1
  rw [hd, Matrix.mulVec_diagonal] at a0 a1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at a0 a1
  have e1 : c₁ = c₃ := mul_right_cancel₀ hs0 a0
  have e2 : c₂ = c₃ := mul_right_cancel₀ hs1 a1
  refine ⟨c₁, hc₁, fun v => ?_⟩
  rw [hd, e2, ← e1]
  funext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- **The free tick multiplies every state of a string by one factor, the same in either sense**
(Sec. II: "A string's free tick therefore multiplies every state of the string by one factor.
Taking the ring the other way turns a string of one sense into a string of the other, with the
same position along its own sense, and no law depends on that direction (Postulate 2), so the
factor is the same in either sense."): `Tick.one_factor` for one sense, with the field `hdir` for
the other.  `2 ≤ L` enters through `Tick.one_factor`.  `Main.free_tick_factor` states it with the
energy of either sense. -/
theorem Tick.same_factor (T : Tick L) (hL : 2 ≤ L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (σ : Bool) (v : Vec), T.U σ *ᵥ v = c • v := by
  obtain ⟨c, hc, h⟩ := T.one_factor hL true
  refine ⟨c, hc, fun σ v => ?_⟩
  cases σ
  · rw [← T.hdir]
    exact h v
  · exact h v

/-- **The factor of the tick of the sense `σ`**: the first diagonal entry of its matrix, the factor
by which it multiplies the string of all 1s, defined without a choice.  `Tick.factor_spec` proves
that it is the factor on every state. -/
def Tick.factor (T : Tick L) (σ : Bool) : ℂ := T.U σ 0 0

/-- a factor by which the tick multiplies every state is the entry `Tick.factor` -/
lemma Tick.factor_of (T : Tick L) (σ : Bool) (c : ℂ) (h : ∀ v : Vec, T.U σ *ᵥ v = c • v) :
    T.factor σ = c := by
  have := congrFun (h e₁) 0
  simpa [Tick.factor, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this

/-- **The tick multiplies every state by its factor** (`Tick.one_factor`, read with
`Tick.factor`).  `2 ≤ L` enters through `Tick.one_factor`. -/
theorem Tick.factor_spec (T : Tick L) (hL : 2 ≤ L) (σ : Bool) (v : Vec) :
    T.U σ *ᵥ v = T.factor σ • v := by
  obtain ⟨c, -, h⟩ := T.one_factor hL σ
  rw [T.factor_of σ c h]
  exact h v

/-- **The tick's factor is a phase**: its modulus is one, the modulus of the factor of
`Tick.one_factor`, so the tick is unitary, as the tick of quantum mechanics is.  `2 ≤ L` enters
through `Tick.one_factor`. -/
theorem Tick.norm_factor (T : Tick L) (hL : 2 ≤ L) (σ : Bool) : ‖T.factor σ‖ = 1 := by
  obtain ⟨c, hc, h⟩ := T.one_factor hL σ
  rw [T.factor_of σ c h]
  exact hc

/-- **The tick is its factor times the identity** (Sec. II: "So no free tick changes the relative
phase: what changes from tick to tick is the global phase."): the tick multiplies both outcomes by
its factor (`Tick.factor_spec`), so it is that factor times the identity (`eq_smul_one_of_keeps`),
and no relative phase of the two outcomes turns under it.  `2 ≤ L` enters through
`Tick.one_factor`. -/
theorem Tick.eq_smul_one (T : Tick L) (hL : 2 ≤ L) (σ : Bool) :
    T.U σ = T.factor σ • (1 : Op) :=
  eq_smul_one_of_keeps (T.U σ) _ (T.factor_spec hL σ e₁) (T.factor_spec hL σ e₂)

/-- **The two senses have one factor**: the field `hdir`, Postulate 2's clause on directions, read
on the factor. -/
theorem Tick.factor_eq (T : Tick L) : T.factor true = T.factor false := by
  unfold Tick.factor
  rw [T.hdir]

/-- **The energy of a string in the sense `σ`**: the energy of the factor by which the tick of that
sense multiplies the string's states.  Sec. II defines the energy of a state by that factor, "A
state that one tick multiplies by `e^{−iΔ}` has energy `ℏΔ/t_c`, as in quantum mechanics", so the
energy is a function `En` of the factor, and states with one factor have one energy.  A factor
fixes `Δ` only up to whole turns, and the choice of the turn is one choice for all states, because
the energy is a function of the factor.  `En` is that function, and the statements below hold for
every such function. -/
def Tick.energy (T : Tick L) (En : ℂ → ℝ) (σ : Bool) : ℝ := En (T.factor σ)

/-- **The two senses of a free string have one energy** (Sec. II: "The two senses have one energy
(above)"): the energy of a sense is the energy of the factor of its tick (`Tick.energy`), and the
two ticks are one map by Postulate 2's clause on directions, so the two factors are one
(`Tick.factor_eq`, the field `hdir`) and the two energies are one, whatever function of the factor
the energy is.  The proof takes the field `hdir` alone.  The field `hfree`, Postulate 1's tick
clause, makes that factor the factor on every state of the string (`Tick.factor_spec`, for
`2 ≤ L`), and `Main.free_tick_factor` states the two together. -/
theorem Tick.energy_eq (T : Tick L) (En : ℂ → ℝ) : T.energy En true = T.energy En false :=
  congrArg En T.factor_eq

/-- **The tick of factor `e^{−iθ}`**: that factor on every state, in either sense, is the tick of
a free string, for any angle `θ`.  It meets `hfree` with the factor itself, since the state of the
moved string is the state before (`Strings.state_in_step`), and `hdir`, its two maps being one. -/
noncomputable def Tick.ofPhase (θ : ℝ) : Tick L where
  U := fun _ => Complex.exp (-(θ : ℂ) * Complex.I) • (1 : Op)
  hfree σ σ' m p q _ := by
    refine ⟨Complex.exp (-(θ : ℂ) * Complex.I),
      by simpa using Complex.norm_exp_ofReal_mul_I (-θ), ?_⟩
    have hs := Strings.state_in_step σ σ' m 1 p q
    rw [one_nsmul, one_nsmul] at hs
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, hs]
  hdir := rfl

end Register.Qubit
