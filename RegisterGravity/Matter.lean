import RegisterGravity.Cosmo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Matter and heat in a string's energy (Secs. IV.C and IV.E)

Sec. IV.E splits the energy that a string holds on average, `ε_s = k_BT_dS`, in two.  The
string's heat, the horizon's temperature times the string's one bit, is `ε_s ln 2`, the vacuum's
energy per string (`Reg.string_split`, `Reg.vacuum_per_string`).  The rest is matter,

  `u = (1 − ln 2) ε_s`  (Eq. (u), `Reg.matter`).

Sec. IV.C counts a body's energy per string of the sphere in this unit: "The body is a mass, and
a mass is matter, not heat, so we count the body's energy per string of the sphere in units of the
matter a string holds on average, `f = E/u`".  The leading order of the amplitude of a body's
share and the derived Eq. (f) are stated with
`Reg.matter`
(`Sources.Approx.share_amplitude`,
`Sources.Derived.fill_fraction`), so the unit is named where it enters.  The mean `u` counts the
body's matter with all other matter.  Apart from the body's energy, the strings of a sphere
about the body hold `u` less the body's part of that mean, `Reg.ownMatter`.  The premise from
which `Main.share_amplitude` derives the exact amplitude sets the body's mean share and this own
matter on the bits of the string on which the count is made (`Sources.P1.string_matter_in_bits`,
`Sources.Derived.share_amplitude_exact`).
Up to v18-69 the amplitude was one premise, `Sources.P1.share_amplitude`, and up to v18-72 a
condition gave it for a share larger than `u` (`Sources.Condition.same_scale`).

* `Reg.matter`, `Reg.matter_eq`: the matter a string holds on average is its mean energy less its
  heat.
* `Reg.ownMatter`: the matter that a string holds on average apart from a body of mass `M`, the
  mean matter less the body's part of that mean, `u − Mc²/R`, with `R = L²/4 − L/2 + 1` the
  register's number of largest rings.
* `Reg.radii_agree`: "For `r ≪ R_Λ` the two agree" (Sec. II).  In the solution without a mass the
  proper distance from the observer along a radial line lies between the areal radius `r` and
  `r/√(1 − r²/R_Λ²)`.
* `Qubit.entropy_lt_of_energies_ne`: two configurations of different energies hold less than one
  bit in their thermal state.  Sec. II gives a free string's two senses one energy, so that the
  string holds one bit; this theorem shows what the equal energies do.  The paper's -6-38-75
  stated a form of it in Sec. IV.C; the present paper states the direct form only, in Sec. II.
* `Reg.split_not_stringwise`: "The split is of the strings' energy as a whole, not string by
  string" (Sec. IV.E).  A string of energy `E` has the heat `k_BT_dS ln 2` of its one bit, so what
  it holds beyond its heat is `E − k_BT_dS ln 2`.  That is the fraction `1 − ln 2` of `E` only for
  a string whose energy is the mean, `E = k_BT_dS`.
-/

namespace Register
namespace Reg

variable (R : Reg)

/-- **Matter** (Secs. IV.C and IV.E, Eq. (u)): of the energy `ε_s` that a string holds on average,
the part that is not heat, `u = (1 − ln 2) ε_s`.  The string's heat, the horizon's temperature
times its one bit, is `ε_s ln 2`, the vacuum's energy per string (`string_split`).  A body is a
mass, and a mass is matter, not heat, so the body's energy per string of a sphere is counted in
this unit (`Sources.Approx.share_amplitude`, `Sources.Derived.fill_fraction`).  The count of bits
sets this mean matter less the body's part of it (`ownMatter`), with the body's mean share, on all
the bits of a string (`Sources.P1.string_matter_in_bits`). -/
noncomputable def matter (εs : ℝ) : ℝ := (1 - R.ln2) * εs

/-- **A string's own matter about a body** (Sec. IV.C): the matter that a string holds on average
apart from a body of mass `M`, `u − Mc²/R`.  The mean `u = (1 − ln 2)ε_s` (`matter`) is over
all the strings, and it counts the body's matter with all other matter: the strings hold
`Ru` of matter in all, with `R = L²/4 − L/2 + 1` their number, one string on each largest ring of
the register (Eq. (counts), `Bridge.counts_exact`), and the body's energy `Mc²` is the part
`Mc²/R` of the mean.  The count is exact: nothing in the definition is at leading order.  Apart from
the body's energy the
strings of a sphere about the body are like all other strings, so they hold on average the mean
less that part.  The count of bits sets this own matter, with the body's mean share, on all the
bits of a string (`Sources.P1.string_matter_in_bits`).  The body's part is the fraction
`Mc²/(Ru)` of `u`, the body's fraction of all the matter inside the horizon, `4.0×10⁻¹²`
for `10¹¹M_⊙` (`Numerics.body_fraction`, which counts the strings as `L²/4`, a relative change of
order `2/L` in that number).  The paper neglects it and takes the own matter as
`u`, in the step `Sources.Approx.share_amplitude`, whose error `Main.share_leading_order` and
`Main.law_whole_bits` bound.
Sec. IV.C: "Apart from the body's energy they are like all other strings, so they also hold matter of their own: `u` per string on average, less the body's part of that average."  "That part is the body's fraction of all the matter inside the horizon, `4×10⁻¹²` for `10¹¹M_⊙`, and we neglect it." -/
noncomputable def ownMatter (εs M : ℝ) : ℝ :=
  R.matter εs - M * R.c ^ 2 / (R.L ^ 2 / 4 - R.L / 2 + 1)

/-- the matter a string holds on average is its mean energy less its heat -/
theorem matter_eq (εs : ℝ) : R.matter εs = εs - R.ln2 * εs := by
  unfold matter
  ring

/-- **The split is of the strings' energy as a whole, not string by string** (Sec. IV.E, in these
words).  Every string has the heat `k_BT ln 2`, the horizon's temperature times its one bit, while
its energy `E` differs from string to string.  What a string of energy `E` holds beyond its heat,
`E − k_BT ln 2`, is the fraction `1 − ln 2` of `E` exactly when `E` is the mean energy `k_BT`. -/
theorem split_not_stringwise (T E : ℝ) :
    E - R.kB * T * R.ln2 = (1 - R.ln2) * E ↔ E = R.kB * T := by
  have h := R.ln2_pos
  constructor
  · intro h1
    have h2 : R.ln2 * (E - R.kB * T) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 h.ne'
    · linarith
  · intro h1
    rw [h1]
    ring

/-- **Proper distance and areal radius agree near the observer** (Sec. II: "For `r ≪ R_Λ` the two
agree").  In the solution without a mass the proper distance from the observer along a radial
line is `s(r) = R_Λ arcsin(r/R_Λ)` (`sdS`, with `proper_distance_exists` and `proper_distance`).
It lies between the areal radius `r` and `r/√(1 − r²/R_Λ²)`, so the two differ by at most the
factor `1/√(1 − r²/R_Λ²)`, which is one for `r ≪ R_Λ`. -/
theorem radii_agree (r : ℝ) (hr0 : 0 ≤ r) (hr : r < R.RL) :
    r ≤ R.sdS r ∧ R.sdS r ≤ r / Real.sqrt (1 - (r / R.RL) ^ 2) := by
  have hRL := R.RL_pos
  have hx0 : 0 ≤ r / R.RL := div_nonneg hr0 hRL.le
  have hx1 : r / R.RL < 1 := (div_lt_one hRL).2 hr
  have hy0 : 0 ≤ Real.arcsin (r / R.RL) := Real.arcsin_nonneg.2 hx0
  have hy1 : Real.arcsin (r / R.RL) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hx1
  have hsin : Real.sin (Real.arcsin (r / R.RL)) = r / R.RL :=
    Real.sin_arcsin (by linarith) hx1.le
  constructor
  · have h := Real.sin_le hy0
    rw [hsin] at h
    unfold sdS
    calc r = R.RL * (r / R.RL) := by field_simp
      _ ≤ R.RL * Real.arcsin (r / R.RL) := mul_le_mul_of_nonneg_left h hRL.le
  · have h := Real.le_tan hy0 hy1
    rw [Real.tan_arcsin] at h
    unfold sdS
    calc R.RL * Real.arcsin (r / R.RL)
        ≤ R.RL * (r / R.RL / Real.sqrt (1 - (r / R.RL) ^ 2)) :=
          mul_le_mul_of_nonneg_left h hRL.le
      _ = r / Real.sqrt (1 - (r / R.RL) ^ 2) := by
          rw [← mul_div_assoc, mul_div_cancel₀ r hRL.ne']

end Reg

namespace Qubit

/-- **Unequal energies would take part of the bit.**  Two configurations of different energies,
`E true ≠ E false`, at an inverse temperature `β ≠ 0`, have Gibbs weights other than `1/2`, and the
binary entropy of the weight is below `ln 2`, one bit.  A free string's two senses have one energy
(`Qubit.Tick.energy_eq`), so they hold one bit (`Main.string_one_bit`); this theorem shows that
the equal energies are what gives the whole bit.  The paper's -6-38-75 stated a form of it in Sec.
IV.C; the present paper states the direct form only, in Sec. II. -/
theorem entropy_lt_of_energies_ne (β : ℝ) (E : Bool → ℝ) (hβ : β ≠ 0) (hE : E true ≠ E false) :
    Entropy.gibbs E β true ≠ 1 / 2 ∧ Real.binEntropy (Entropy.gibbs E β true) < Real.log 2 := by
  have h1 := Real.exp_pos (-β * E true)
  have h2 := Real.exp_pos (-β * E false)
  have hne : Entropy.gibbs E β true ≠ 1 / 2 := by
    unfold Entropy.gibbs
    rw [Fintype.sum_bool]
    intro h
    rw [div_eq_iff (by positivity)] at h
    have he : Real.exp (-β * E true) = Real.exp (-β * E false) := by linarith
    have hmul : β * E true = β * E false := by
      have := Real.exp_injective he
      linarith
    exact hE (mul_left_cancel₀ hβ hmul)
  refine ⟨hne, ?_⟩
  rw [Real.binEntropy_lt_log_two]
  rwa [← one_div]

end Qubit
end Register
