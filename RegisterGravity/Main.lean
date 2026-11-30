import RegisterGravity.Sources
import RegisterGravity.Premises
import RegisterGravity.Numerics
import RegisterGravity.Singer
import RegisterGravity.TwoCells
import RegisterGravity.Pairing
import RegisterGravity.Interpolation
import RegisterGravity.Strings
import RegisterGravity.Constant

/-!
# The paper's results, from the sources and nothing else (Secs. II–VI)

Each theorem here is one of the paper's results, stated with the definitions of `Sources.lean` as
its only hypotheses: a sentence of Postulate 1 or 2 or a definition of Sec. II (`P1.`, `P2.`), a
statement of thermodynamics (`Thermo.`), the gates of quantum mechanics (`QM.`) or a theorem of
the manifold's geometry, mathematics cited (`Geometry.`), a condition that defines
the quantity the result treats (`Condition.`), a result derived here from those (`Derived.`,
each with its own theorem below, or that theorem's conclusion at every time, whose premises a
result that takes it supposes at every time, as its line `rests on:` names them), a step at
leading order in `1/L`
whose exact form a theorem below
derives (`Approx.`), the units the results are stated in (`Units.`), or a premise that no source
states and the files do not derive, listed as open (`Open.`), a namespace that holds none.  The
rule of Sec. IV.C by which a string carries a body's information, which the files up to v18-68
took as a premise (`P1.carriers_by_amplitude`), with the distribution of a string's threshold as
a premise of thermodynamics (`Thermo.max_entropy_threshold`), is derived in `carriers_exact`.  Its premises are the
change of a string's phase with the body's, the body's change and the turn of the rest of the
string's energy one way or the other (`P1.phase_with_body`), the share's equal
parts, one per tick for each of the string's `L` bits (`P1.share_in_parts`), the rule that a
string carries when the tick keeps its phase against the body's (`P1.carriers_hold_phase`), and
the spread of the strings' energies (`Thermo.energies_thermal`).  `galactic_law` and `scale_mean` take the rule to leading order in
`1/L` (`Approx.carriers_leading`), and `carriers_leading_order` and `law_bounds` bound that
step.  `phase_under_tick` states the tick's action on the phase of a string of the register,
with the amplitude `ε = h/L` that one tick adds (`P1.share_in_parts`), and `phase_against_body`
states it for the string's phase against the body (`P1.phase_with_body`), over any number of
ticks and whatever the body's changes are.  The amplitude of the share, which the files up to v18-69 took as one premise,
`h = √(E/u)` (`P1.share_amplitude`), is derived in `share_amplitude`
(`Derived.share_amplitude_exact`), at every share.  Its premises
are the mass energy found in the bits of its cells, which adds over cells (`P1.mass_in_bits`)
and is the same in every cell (`P2.cells_hold_alike`), the body's mean share and the string's
own matter, the strings' mean matter less the body's part of it (`Reg.ownMatter`), on all the
bits of the one string on which the count is
made (`P1.string_matter_in_bits`), the share filling whole bits of the string, with `h` their
amplitude against that of the rest of the string's bits (`P1.share_bits`), and the bits as the
possible outcomes, alike (`P1.ring_bits_alike`).  Up to v18-72 the count ended at `E = u`, and
for a larger share the result took `h = √(E/u)` as a condition (`Condition.same_scale`); the
condition is gone.  `fill_fraction`, `galactic_law`, `law_bounds`
and `scale_mean` take the amplitude to leading order in `1/L` and with the body's part of the
strings' mean matter neglected, `h = √(E/u)`
(`Approx.share_amplitude`);
`share_leading_order` bounds that step in `h`, and `law_whole_bits` bounds what it changes in
the law.  The gates of
Sec. IV.A, the paper's
input from quantum mechanics, are the premise
of `return_bound`.
The proofs apply
the theorems of the other files, with short arguments joining them.

The command `#premises` at the end checks every theorem of this file at build time: each hypothesis
that is a proposition must be a definition of `Sources.lean`; each class must be one of the classes
that `Premises.lean` lists (`NeZero`, `Nonempty`, `Fintype`, `DecidableEq`), at a variable of the
result; and each object's type must be one of the types listed in `Premises.lean`, with its rules
on finite types `Fin e` and on subtypes.  The premise ledger prints the full type of every
hypothesis, object and class; whether the type of an object carries a condition of its own beyond
those rules, as an element of `Fin n` supposes `n > 0`, the build does not decide.  Its output is
the file `premises_output.txt`, which the
continuous integration compares with the output of the build.  The command also checks that every
result takes something from a source: a premise of Postulate 1 or 2, of thermodynamics, of quantum
mechanics or of the cited geometry, a derived statement, or an object of a structure that carries
clauses of the postulates.  A result that takes nothing and states no instance of such a
structure fails the build; `register_in_band` and `numbering_start` state an instance.  The
command checks that every derived statement is the conclusion of a result that takes something
from a source, or is such a statement at every time, and that every theorem of this file's
namespace that stands before the command is among the results it is given.  It checks that no
result names a measured number: a constant of `Numerics.lean`, a decimal or a whole number above
100, in its statement or in a definition under it, but for `register_in_band`, which states an
instance.  These checks read
what a result takes.  Whether the conclusion needs a premise depends on the statement, and no
check tests it.  A result may state, beside what its premises give, a step of mathematics that
needs none of them, as `coding_step` states the count of a code's conditional states and
`ring_through_two_cells` the geodesic through two points.  Where a part of a result is known to
need no premise, its docstring says so.  A side condition states the case that the paper treats,
a positive radius or at least one qubit (`1 ≤ N`), and some conclusions hold beyond their
conditions, as the field of `hubble` does at every `r`.
-/

open Horizon Finset Filter Topology Register.Sources

namespace Register.Main

variable {L : ℕ}

/-- **The count** (Sec. II, Eq. (counts)): `L/2` largest rings through every cell, `2C + 2L = L² + 4`
cells, `4R + 2L = L² + 4` largest rings, `C = 2R`.  Sources: Postulate 2's clauses on incidence
(the structure `Horizon`), whose fourth gives `4 ≤ L` (`Horizon.four_le`). -/
theorem count (H : Horizon L) :
    (∀ P : H.Cell, 2 * (H.through P).card = L) ∧
    2 * Fintype.card H.Cell + 2 * L = L ^ 2 + 4 ∧
    4 * Fintype.card H.Loop + 2 * L = L ^ 2 + 4 ∧
    Fintype.card H.Cell = 2 * Fintype.card H.Loop :=
  H.counts H.four_le

/-- **The symmetry of space** (Sec. II, "The symmetry of space": "Every law is therefore the same
at every place and in every direction: the symmetry of space").  A slot is a geodesic of the
space at an instant, a place and a direction.  The admissible drawings run every ring along one
slot that closes with a largest ring's length (`Symmetry.admissible`, with `Closes`).  The law
`f` has one value `v`, and at every slot `σ` the values that it takes at the crossings of a ring
with a cell which the admissible drawings put at `σ` are `v` and no other: the same at every
place and in every direction.  The equality of the law at two crossings does not use where the
drawings put them: the two clauses of Postulate 2 on laws make every law the same at every
crossing (`hsym`, `hdir`, `Symmetry.laws_same`).  The slots enter through Postulate 1's first
sentence applied to them, by which every slot holds a crossing (`hclose`), so that the set of
values at a slot is not empty.  `Symmetry.lawAt_same` states the symmetry with plain hypotheses
for the space the rings describe.  The statement does not state that the geometry is the same
at every slot (`Solution.geometry_same_slots`, used in `chain`), nor that space is a space
form.  Sources: Postulate 2's two clauses on laws, for the law `f` (`hsym`, `hdir`); Postulate
1's first sentence applied to the space at an instant, at its slots (`hclose`), as `chain`
takes it. -/
theorem symmetry_of_space {H : Horizon L} {Slot V : Type*} (f : H.Cell → H.Loop → V)
    (hsym : P2.homogeneous H f) (hdir : P2.directions H f) (Closes : Slot → Prop)
    (hclose : P1.slice_qubits H Closes) :
    ∃ v, ∀ σ : Slot,
      {w | ∃ D ∈ _root_.Symmetry.admissible H (fun t => t ∈ Set.univ ∧ Closes t),
        ∃ l, ∃ x ∈ H.cells l, D x l = σ ∧ f x l = w} = {v} := by
  obtain ⟨l₀, -, -⟩ := H.two_loops
  obtain ⟨x₀, h₀, -⟩ := H.loops_meet l₀ l₀
  refine ⟨f x₀ l₀, fun σ => Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨D, hD, l, x, hx, hσ⟩ := hclose σ (Set.mem_univ σ)
    exact ⟨D, hD, l, x, hx, hσ, _root_.Symmetry.laws_same f hsym hdir l x hx l₀ x₀ h₀⟩
  · rintro w ⟨D, -, l, x, hx, -, rfl⟩
    exact _root_.Symmetry.laws_same f hsym hdir l x hx l₀ x₀ h₀

/-- **The horizon's entropy is one bit per ring** (Sec. II, Eq. (S)).  The second part writes the
count of the rings (`count`) with `S_hor`; it takes the structure and the condition `R.L = L`, and
no premise of thermodynamics.  A horizon's entropy is that of the strings that describe it
(`Bridge.horizonEntropy`), its state a distribution on the strings' senses.  Sources: the thermal
state of free strings, the product of their own, each over the string's two senses
(thermodynamics; `hfree`, `hq`); the two senses of a string with one energy: the energy of a sense
is the energy of the factor of its tick, and the two ticks are one map by Postulate 2's clause on
directions (the field `hdir` of `Tick`), so the two energies are one (`Qubit.Tick.energy_eq`);
Postulate 2's fourth clause, which gives
`4 ≤ L` (`Horizon.four_le`); and the condition `R.L = L`. -/
theorem horizon_entropy (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ)
    (P : (H.Loop → Bool) → ℝ) (q : H.Loop → ℝ) (hfree : Thermo.free_strings H P q)
    (hq : Thermo.senses_thermal T β En q) :
    Bridge.horizonEntropy H P = Fintype.card H.Loop * Real.log 2 ∧
    (Fintype.card H.Loop : ℝ) * Real.log 2 = R.Shor * (1 - 2 / R.L + 4 / R.L ^ 2) :=
  Bridge.horizon_entropy H R H.four_le hRL T β En P q hfree hq

/-- **Jacobson's step at every point** (Sec. III): with one entropy density `η₀ ≠ 0` on every
local horizon, `R_ab k^a k^b = κ T_ab k^a k^b` for every null `k` at every point, with
`κ = 2πk_B/(ℏcη₀)`.  The local Rindler horizon through a point, generated by `k` and held by the
boost of acceleration `a`, changes its area as the Raychaudhuri equation says, `R_ab k^a k^b` per
unit of `−λ dλ dA` (`Geometry.raychaudhuri`); its entropy changes as `η₀` times its area
(`P1.local_entropy`); and the energy that crosses it, the boost-energy flux of matter,
`(a/c²) T_ab k^a k^b` per unit, is heat at the temperature of its period (`Thermo.local_clausius`).
At `a = 1` that temperature is `ℏ/(2πck_B)` (`Reg.La_lap`), and the acceleration cancels in any
case.  Sources: the Raychaudhuri equation (Lorentzian geometry); the register's
entropy on a local horizon (Postulate 1's first sentence applied to the local horizon's entropy),
for a density that is the same on every local horizon, which the conclusion takes as its
hypothesis and `jacobson_G` and `einstein` meet with Postulate 2's clauses; the energy that
crosses a local horizon is heat at its temperature (thermodynamics).  It takes the register, the
structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem jacobson_step {H : Horizon L} (R : Reg) (η : H.Cell → H.Loop → ℝ)
    (M : Einstein.Spacetime) (dA dS : M.Pt → (Fin 4 → ℝ) → ℝ) (hray : Geometry.raychaudhuri M dA)
    (hent : P1.local_entropy H η M dS dA) (hcl : Thermo.local_clausius R M dS) :
    Derived.clausius H R η M := by
  intro η₀ hη0 hη p k hk
  reg_facts R
  -- the boost of acceleration `1`, at the temperature of its period
  have hT : Thermo.horizon_thermal R 1 (R.ℏ / (R.La 1 * R.tc) / R.kB) := by
    show R.kB * (R.ℏ / (R.La 1 * R.tc) / R.kB) = R.ℏ / (R.La 1 * R.tc)
    field_simp
  have h1 := hcl 1 _ one_pos hT p k hk
  rw [show dS p k = η₀ * dA p k from hent η₀ hη p k hk, hray p k hk, R.La_lap 1 one_pos] at h1
  -- `(1/c²) T(k, k) = (ℏ/2πck_B) η₀ R(k, k)`
  have hT0 : R.ℏ / (2 * R.pi * R.c / 1) / R.kB ≠ 0 := by positivity
  have hR : Einstein.quad (M.ric p) k = 1 / R.c ^ 2 * Einstein.quad (M.stress p) k /
      (R.ℏ / (2 * R.pi * R.c / 1) / R.kB * η₀) := by
    rw [h1]; field_simp
  rw [hR]
  field_simp

/-- **Newton's constant from Jacobson's step, for any entropy density** (Sec. III): with one
entropy density on every local horizon, the register's law `η` read at a cell, positive, Jacobson's
step gives `G = c³k_B/(4ℏη(x₀, l₀))`, whatever the density's value.  `jacobson_G` and
`jacobson_G_exact` give it at the count's density, at leading order and exactly;
`lambda_with_mass` takes it for any density.  Sources: Postulate 2's two clauses on laws, for the
entropy density; Jacobson's step at every point (`Derived`, `jacobson_step`); the static weak field
(Lorentzian geometry); and the conditions: a cell on a ring, where the density is read, the density
positive, matter at rest at the point, Newton's law defining `G`.  It takes the register, the
structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem jacobson_G_density {H : Horizon L} (R : Reg) (G : ℝ)
    (η : H.Cell → H.Loop → ℝ) (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (hη : Condition.pos (η x₀ l₀))
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M) (p : M.Pt) (A ρ : ℝ)
    (hweak : Geometry.weak_field M p A) (hdust : Condition.dust R M p ρ)
    (hN : Condition.newton_G R G A ρ) :
    Derived.jacobson_G_density R G (η x₀ l₀) :=
  Solution.jacobson_G_from_sources R G η hsym hdir h₀ _
    (show (0 : ℝ) < η x₀ l₀ from hη).ne' rfl M hcl p A ρ hweak hdust.1 hdust.2 hN

/-- **Newton's constant from Jacobson's step with the count's density, at leading order in `1/L`**
(Sec. III): `G = c³k_B/(4ℏη)`.  The density is that of the horizon of the solution without a mass,
whose radius is `R_Λ` (`Reg.horizon_radius_eq`), with the count's `L²/4` rings (`Approx`).
Sources: Postulate 2's two clauses on laws, for the entropy density; Jacobson's step at every point
(`Derived`, `jacobson_step`), without the conservation law; the static weak field (Lorentzian
geometry); the constant of the solution without a mass (`Derived`); the count's density at leading
order (`Approx`);
and the conditions: the crossing `(x₀, l₀)` is one (`h₀`), the horizon's radius, matter at rest at
the point, Newton's law defining `G`.  It takes the register, the structure `Horizon`, which carries
Postulate 2's clauses on incidence. -/
theorem jacobson_G {H : Horizon L} (R : Reg) (G : ℝ) (η : H.Cell → H.Loop → ℝ)
    (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (Λ rh : ℝ)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (hcount : Approx.count_density H R η l₀ x₀ rh)
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M) (p : M.Pt) (A ρ : ℝ)
    (hweak : Geometry.weak_field M p A) (hdust : Condition.dust R M p ρ)
    (hN : Condition.newton_G R G A ρ) :
    Derived.jacobson_G R G := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hc : η x₀ l₀ = R.kB * (R.Rhor * R.ln2) / (4 * R.pi * rh ^ 2) := hcount
  have hη : η x₀ l₀ = R.η := by rw [hc, hr]; rfl
  exact Solution.jacobson_G_from_sources R G η hsym hdir h₀ R.η (Solution.eta_pos R).ne' hη
    M hcl p A ρ hweak hdust.1 hdust.2 hN

/-- **Newton's constant from Jacobson's step with the count's exact density** (Sec. III.C):
`G = c³k_B/(4ℏη(1 − 2/L + 4/L²))`, with the count's `L²/4 − L/2 + 1` rings on the horizon of the
solution without a mass (`Bridge.counts_exact`, `Reg.horizon_radius_eq`).  Sources: those of
`jacobson_G`, with the count's exact density derived in place of the leading-order step, from
Postulate 1's first sentence for the horizon's entropy (`hhor`), the thermal state of free strings,
each over the string's two senses (thermodynamics; `hfree`, `hq`), and the two senses of a string
with one energy: the energy of a sense is the energy of the factor of its tick, and the two ticks
are one map by Postulate 2's clause on directions (the field `hdir` of `Tick`), so the two energies
are one (`Qubit.Tick.energy_eq`), as
`horizon_entropy` says, which give the horizon one bit for each largest ring
(`Bridge.horizon_entropy`); Postulate 2's fourth clause, which gives the count's `4 ≤ L`
(`Horizon.four_le`); and the condition `R.L = L`. -/
theorem jacobson_G_exact {H : Horizon L} (R : Reg) (G : ℝ)
    (η : H.Cell → H.Loop → ℝ) (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀)
    (hRL : Condition.same_L R L) (Λ rh : ℝ)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ)
    (P : (H.Loop → Bool) → ℝ) (q : H.Loop → ℝ) (hfree : Thermo.free_strings H P q)
    (hq : Thermo.senses_thermal T β En q) (hhor : P1.horizon_entropy H R η l₀ x₀ rh P)
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M) (p : M.Pt) (A ρ : ℝ)
    (hweak : Geometry.weak_field M p A) (hdust : Condition.dust R M p ρ)
    (hN : Condition.newton_G R G A ρ) :
    Derived.jacobson_G_exact R G := by
  have hL : 4 ≤ L := H.four_le
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  -- the horizon's entropy, one bit for each largest ring, over its area
  have hS := (Bridge.horizon_entropy H R hL hRL T β En P q hfree hq).1
  have hA : 4 * R.pi * rh ^ 2 ≠ 0 := by
    have := R.pi_pos; have := hrh.1; positivity
  have hc : η x₀ l₀ = R.kB * (Fintype.card H.Loop * R.ln2) / (4 * R.pi * rh ^ 2) := by
    have h : η x₀ l₀ * (4 * R.pi * rh ^ 2) = R.kB * Bridge.horizonEntropy H P := hhor
    rw [hS] at h
    rw [eq_div_iff hA, h, R.ln2_def]
  have hη : η x₀ l₀ = R.η * (1 - 2 / R.L + 4 / R.L ^ 2) := by
    rw [hc, hr, (Bridge.counts_exact H R hL hRL).1]
    unfold Reg.η Reg.Shor Reg.Ahor
    ring
  have hne : R.η * (1 - 2 / R.L + 4 / R.L ^ 2) ≠ 0 :=
    (mul_pos (Solution.eta_pos R) R.count_factor_pos).ne'
  exact Solution.jacobson_G_from_sources R G η hsym hdir h₀ _ hne hη M hcl p A ρ hweak
    hdust.1 hdust.2 hN

/-- **`G` at leading order** (Sec. III.C): the `G` of the count's exact density
(`Derived.jacobson_G_exact`) times `1 − 2/L + 4/L²` is the leading-order `G` of `Derived.jacobson_G`,
and it exceeds that `G` by less than `8/3L` of it, about one part in `10⁶¹`: so much the step
`Approx.count_density` changes `G`.  Sources: `G` from the exact density (`Derived`); Postulate 2's
fourth clause, which gives the count's `4 ≤ L` (`Horizon.four_le`); and the condition `R.L = L`. -/
theorem G_leading_order (H : Horizon L) (R : Reg) (G : ℝ) (hRL : Condition.same_L R L)
    (hJ : Derived.jacobson_G_exact R G) :
    G * (1 - 2 / R.L + 4 / R.L ^ 2) = R.c ^ 3 * R.kB / (4 * R.ℏ * R.η) ∧
    0 ≤ G - R.c ^ 3 * R.kB / (4 * R.ℏ * R.η) ∧
    G - R.c ^ 3 * R.kB / (4 * R.ℏ * R.η)
      < 8 / (3 * R.L) * (R.c ^ 3 * R.kB / (4 * R.ℏ * R.η)) := by
  have h4 : (4 : ℝ) ≤ R.L := by
    have hL' : 4 ≤ L := H.four_le
    have hRL' : R.L = L := hRL
    rw [hRL']; exact_mod_cast hL'
  exact R.G_exact_bound G h4 hJ

/-- **The chain** (Secs. II–IV.D): `Λ = 3/R_Λ²`, `G = c³ℓ_c²/(πℏ ln 2)`, `GΛ = 12πc³/(ℏL² ln 2)`,
`k_BT = E_c/L`, and the horizon's heat is the vacuum's energy `E_Λ` to relative order `2/L`.
Sources: Postulate 2's clauses on laws (for the laws and for the entropy density); the thermal
state over each string's two senses and free strings (thermodynamics); the two senses of a string
with one energy: the energy of a sense is the energy of the factor of its tick, and the two ticks
are one map by Postulate 2's clause on directions (the field `hdir` of `Tick`), so the two energies
are one (`Qubit.Tick.energy_eq`); the bits as outcomes (Postulate 1); Postulate 1's
first sentence applied to the geometry and to the space at an instant;
Sec. II's cell and Postulate 2's last sentence, with its first clause, for the rings through the
observer's cell drawn in space, in the order of each ring's cells that the structure `Positions`
carries (`P`);
Jacobson's step at every point (`Derived`,
`jacobson_step`); the first law for every observer and the horizon of the solution without a mass
thermal at the temperature of its period, for its surface gravity (thermodynamics); the Killing–Hopf
theorem, Einstein's
constraint, the contracted Bianchi identity and the static weak field (Riemannian and Lorentzian
geometry); the count's density at leading order in `1/L` (`Approx`); Postulate 2's fourth clause
in the paper's words, which gives `4 ≤ L` (`Horizon.four_le`); and the conditions: the crossing
`(x₀, l₀)` is one (`h₀`), the radius of the horizon of the solution without a mass, no matter
without a mass, `Λ` the vacuum's constant, matter at rest in the weak field, Newton's law defining
`G`.  `R.L = L` is no condition of the result: the proof derives it, since the drawn ring through
`x₀` closes with `Lℓ_c` (`hdrawn`), every great circle of the space at an instant closes with
`R.L ℓ_c` (`hslice`), and a closed curve has one least period. -/
theorem chain {H : Horizon L} {Slot V Gm Sp : Type*} (R : Reg) {Λ : ℝ} (P : H.Positions)
    (f : H.Cell → H.Loop → V) (hsym : P2.homogeneous H f) (hdir : P2.directions H f)
    (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ) (q : H.Loop → ℝ)
    (hthermal : Thermo.senses_thermal T β En q) (Pst : (H.Loop → Bool) → ℝ)
    (hfree : Thermo.free_strings H Pst q)
    (read : ∀ l : H.Loop, {X // X ∈ H.cells l} → ℝ) (halike : P1.bits_alike H read)
    (geom : Slot → Gm) (hgeom : P1.geometry_qubits H f q read Pst geom)
    (Closes : Slot → Prop) (hclose : P1.slice_qubits H Closes)
    (sp : Sp) (embedSp : (K : ℝ) → Space.SpaceForm K → Sp)
    (hKH : Geometry.space_form geom Closes sp embedSp)
    (η : H.Cell → H.Loop → ℝ) (hsymη : P2.homogeneous H η) (hdirη : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (rh : ℝ)
    (hcount : Approx.count_density H R η l₀ x₀ rh)
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M)
    (hfirst : Thermo.first_law_local M) (hbianchi : Geometry.bianchi M) (hnm : Condition.no_matter M)
    (hΛ : Condition.vacuum_constant M Λ) (hcon : Geometry.constraint M Λ sp embedSp)
    (hslice : P1.slice_form_qubits H R sp embedSp)
    (hdrawn : P2.rings_drawn H P R sp embedSp x₀)
    (G : ℝ) (Mw : Einstein.Spacetime) (hclw : Derived.clausius H R η Mw) (pw : Mw.Pt) (A ρw : ℝ)
    (hweak : Geometry.weak_field Mw pw A) (hdust : Condition.dust R Mw pw ρw)
    (hN : Condition.newton_G R G A ρw) (hrh : Condition.horizon_radius R G Λ rh)
    (Temp : ℝ) (I1 : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) Temp) :
    Λ = 3 / R.RL ^ 2 ∧ G = R.c ^ 3 * R.ℓc ^ 2 / (R.pi * R.ℏ * R.ln2) ∧
    G * Λ = 12 * R.pi * R.c ^ 3 / (R.ℏ * R.L ^ 2 * R.ln2) ∧
    R.kB * Temp = R.Ec / R.L ∧
    R.kB * Temp * Bridge.horizonEntropy H Pst = R.EΛ * (1 - 2 / R.L + 4 / R.L ^ 2) := by
  -- `R.L = L`: the drawn ring through `x₀` closes with `Lℓ_c` and every great circle of the slice
  -- with `R.L ℓ_c`, and a closed curve has one least period
  have hRL : R.L = L := by
    have hstate := Solution.state_same T β En q hthermal read halike Pst hfree
    have hs : ∀ l x, x ∈ H.cells l → ∀ l' y, y ∈ H.cells l' →
        Solution.crossingState q read Pst x l = Solution.crossingState q read Pst y l' :=
      fun l x hx l' y hy => (hstate l x hx).trans (hstate l' y hy).symm
    have hsame := Solution.geometry_same_slots f hsym hdir _ hs geom hgeom
    have hcl' : ∀ σ, Closes σ := fun σ =>
      ((_root_.Symmetry.mem_described_admissible _ σ).1 (hclose σ (Set.mem_univ σ))).2
    obtain ⟨K, c, hc⟩ := hKH hsame hcl'
    obtain ⟨Γ, hK, hΓ, rfl⟩ := Space.slice_sphere c (hslice K c hc)
    have hS := hslice K _ hc
    obtain ⟨γ, pl, h1, -, -⟩ := hdrawn K Γ hK hΓ hc
    obtain ⟨hγ, hcL⟩ := h1 l₀ h₀
    have hcR := ((_root_.Symmetry.mem_described_admissible _ _).1 (hS (γ l₀ h₀) hγ)).2
    obtain ⟨P1, hP1, hr1, hmin1, hv1⟩ := hcL
    obtain ⟨P2, hP2, hr2, hmin2, hv2⟩ := hcR
    have hPP : P1 = P2 := le_antisymm (hmin1 P2 hP2 hr2) (hmin2 P1 hP1 hr1)
    have e : (L : ℝ) * R.ℓc = R.L * R.ℓc := by rw [← hv1 0, ← hv2 0, hPP]
    exact (mul_right_cancel₀ R.ℓc_pos.ne' e).symm
  exact Solution.chain_from_sources R P f hsym hdir T β En q hthermal Pst hfree read halike geom
    hgeom Closes hclose sp embedSp hKH η hsymη hdirη h₀ rh hcount M hcl hfirst hbianchi hnm hΛ hcon
    hslice hdrawn G Mw hclw pw A ρw hweak hdust.1 hdust.2 hN hrh Temp I1 H.four_le hRL

/-- **The horizon of the solution without a mass is at `R_Λ`** (Sec. IV.D): from `Λ = 3/R_Λ²`
(`Solution.cosmological_constant_from_sources`), the de Sitter solution's `f` vanishes at `R_Λ`.
Sources: those of `chain` for `Λ`, among them the thermal state over each string's two senses
(thermodynamics), the two senses of a string with one energy: the energy of a sense is the energy of
the factor of its tick, and the two ticks are one map by Postulate 2's clause on directions (the
field `hdir` of `Tick`), so the two energies are one (`Qubit.Tick.energy_eq`), the order of each
ring's cells that the
structure `Positions` carries (`P`, for the rings drawn), and the free strings (Postulate 1 with
thermodynamics), which make the state at every crossing the same,
no string correlated with
another (`Solution.state_same`); the value of the entropy density does not enter, since there is no
matter, only that it is positive (a condition), as Jacobson's step needs.  The rings through the
observer's cell, drawn (`hdrawn`), close with `Lℓ_c` and every great circle with `R.L ℓ_c`
(`hslice`), so the two together give `L = R.L`, which `chain` derives in the same way.  It takes the
register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem deSitter_horizon {H : Horizon L} {Slot V Gm Sp : Type*} (R : Reg)
    {Λ : ℝ} (P : H.Positions) (f : H.Cell → H.Loop → V) (hsym : P2.homogeneous H f)
    (hdir : P2.directions H f)
    (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ) (q : H.Loop → ℝ)
    (hthermal : Thermo.senses_thermal T β En q) (Pst : (H.Loop → Bool) → ℝ)
    (hfree : Thermo.free_strings H Pst q)
    (read : ∀ l : H.Loop, {X // X ∈ H.cells l} → ℝ) (halike : P1.bits_alike H read)
    (geom : Slot → Gm) (hgeom : P1.geometry_qubits H f q read Pst geom)
    (Closes : Slot → Prop) (hclose : P1.slice_qubits H Closes)
    (sp : Sp) (embedSp : (K : ℝ) → Space.SpaceForm K → Sp)
    (hKH : Geometry.space_form geom Closes sp embedSp)
    (η : H.Cell → H.Loop → ℝ) (hsymη : P2.homogeneous H η) (hdirη : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (hη : Condition.pos (η x₀ l₀))
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M)
    (hfirst : Thermo.first_law_local M) (hbianchi : Geometry.bianchi M) (hnm : Condition.no_matter M)
    (hΛ : Condition.vacuum_constant M Λ) (hcon : Geometry.constraint M Λ sp embedSp)
    (hslice : P1.slice_form_qubits H R sp embedSp)
    (hdrawn : P2.rings_drawn H P R sp embedSp x₀) (G : ℝ) :
    Derived.deSitter_horizon R G Λ :=
  (R.deSitter G Λ).2 (Solution.cosmological_constant_from_sources R P f hsym hdir T β En q
    hthermal Pst hfree read halike geom hgeom Closes hclose sp embedSp hKH η hsymη hdirη h₀
    (show (0 : ℝ) < η x₀ l₀ from hη).ne' M hcl hfirst hbianchi hnm hΛ hcon hslice hdrawn)

/-- **The cell from Newton's constant** (Sec. III.C): `ℓ_c = √(π ln 2 · ℏG/c³) = √(π ln 2) ℓ_P`.
Source: `G` from Jacobson's step with the count (`Derived.jacobson_G`). -/
theorem cell_from_G (R : Reg) (G : ℝ) (hJ : Derived.jacobson_G R G) :
    R.ℓc = Real.sqrt (R.pi * R.ln2 * R.ℏ * G / R.c ^ 3) ∧
    R.ℓc = Real.sqrt (R.pi * R.ln2) * R.ℓP G :=
  R.cell_from_G G hJ

/-- **Bekenstein and Hawking's quarter is one bit per ring** (Sec. III.C).  The first part writes
`S_hor` with `R_Λ` by their definitions and takes no premise.  Source: `G` from Jacobson's step
with the count (`Derived.jacobson_G`). -/
theorem entropy_quarter (R : Reg) (G : ℝ) (hJ : Derived.jacobson_G R G) :
    R.Shor = R.pi ^ 2 * R.RL ^ 2 * R.ln2 / R.ℓc ^ 2 ∧
    R.Shor = R.pi * R.RL ^ 2 / R.ℓP G ^ 2 ∧
    R.Shor = R.Ahor / (4 * R.ℓP G ^ 2) ∧ R.ringShare = 4 * R.ℓP G ^ 2 * R.ln2 :=
  R.entropy_quarter G hJ

/-- **Newton's law and Padmanabhan's equipartition** (Secs. III.C and IV.B): about a mass at rest
its pull, the field it adds to the solution at the solution's constant `Λ` (`Reg.pull`), is
`GM/r²` at every `Λ`; and `Mc² = 2N_s(r) k_BT_a ln 2`, two Landauer energies per string of the
sphere, at the Unruh temperature of the pull.  The first part follows from the conditions `r > 0`
and `a` is the pull by the definitions `gSdS` and `pull` and takes no premise.  Sources: `G`
(`Derived`); the definitions `gSdS` and `pull` on the metric function `fSdS`; the horizon thermal
at the acceleration `a` (thermodynamics); and the conditions: `r > 0`, `a > 0`, `a` is the pull.
`newton_on_solution` states the law for the field of the mass read off the metric of the solution
about the body (`Derived.schwarzschild_deSitter`), which meets the last condition.  The
temperature that an observer held at the field of the solution sees, within `E_c/L` above the
Unruh temperature of that field, is `temperature_near_body`. -/
theorem newton (R : Reg) (G M Λ r a T : ℝ) (hr : Condition.pos r) (ha0 : Condition.pos a)
    (hJ : Derived.jacobson_G R G) (ha : Condition.pull_of R G M Λ r a)
    (I1 : Thermo.horizon_thermal R a T) :
    a = G * M / r ^ 2 ∧ M * R.c ^ 2 = 2 * R.Ns r * (R.kB * T * R.ln2) ∧
    a / R.ac = (M / R.mc) / (R.pi * R.n r ^ 2 * R.ln2) :=
  R.newton G M Λ r a T hr ha0 hJ ha I1

/-- **The entropy a mass removes** (Sec. IV.C): `Lα`, `2πMcR_Λ/ℏ`.  The first part takes `G`, and
the fourth takes the thermal horizon with the constant.  The second, third and fifth parts are
arithmetic with the definitions of `α` and `R_Λ` and take no premise.  Sources: `G` and the
constant `Λ = 3/R_Λ²` (`Derived`); the horizon of the solution without a mass thermal at the
temperature of its period, for its surface gravity `−g(r_h)` (thermodynamics), which the constant
makes the lap (`Reg.thermal_lap`); and the condition: `r_h` the radius of that horizon. -/
theorem entropy_removed (R : Reg) (G M Λ rh T : ℝ) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (I1 : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) T) :
    2 * R.pi * (G * M / R.c ^ 2) / R.ℓc = 2 * R.α M / R.ln2 ∧
    (R.L / 2) * (2 * R.α M / R.ln2) * R.ln2 = R.L * R.α M ∧
    R.L ^ 2 / 4 * R.ln2 - (R.L - 2 * R.α M / R.ln2) ^ 2 / 4 * R.ln2
      = R.L * R.α M - R.α M ^ 2 / R.ln2 ∧
    R.L * R.α M = M * R.c ^ 2 / (R.kB * T) ∧
    R.L * R.α M = 2 * R.pi * M * R.c * R.RL / R.ℏ :=
  R.entropy_removed G M T hJ (R.thermal_lap G Λ rh T hdS hrh.1 hrh.2 I1)

/-- **The entropy a mass removes within a sphere** (Sec. III.C, after Eq. (newton)): about a body of
mass `M` at rest, in the solution with its constant `Λ = 3/R_Λ²`, let `ρ(s)` be the areal radius of
the sphere at geodesic distance `s` from the body's center, from its surface at `s = b` out to `r`,
and `D(s)` the sphere's shortfall in area against a sphere of the same area in the solution without
the mass, at the same `Λ`.  At a ring's share, one bit per ring, the shortfall removes between
`S_M(r − b)` and `S_M(r − b)/√f_min`, with `f_min` the smaller value of the metric function at the
two ends (`Reg.shortfall_removes`): to first order in `GM/c²ρ(b)` and `ρ(r)²/R_Λ²`, far outside the
body, it removes `S_M(r) = 2πnα = 2πMcr/ℏ`, the fraction `2GM/c²r` of the strings' entropy
`N_s(r) ln 2` (`Reg.removed_fraction`).  The paper reads this as the mass lowering the count of
Eq. (N) by that fraction, so that Eq. (newton) holds to first order; that reading is no part of
the statement.  At `r = R_Λ` the formula gives Eq. (SM), `Lα`.  The third, fourth and sixth parts
are arithmetic with the definitions of `S_M`, `α` and `R_Λ` and take no premise.  Sources: `G`
and the constant of the solution without a mass (`Derived`); and the conditions: `M > 0`, `ρ` the
areal radius along a radial geodesic, and `D` the shortfall.  The metric function of the solution
about the body enters the two conditions as the definition `Reg.fSdS`, which
`Main.schwarzschild_deSitter` derives, and that solution has the same constant
(`Main.lambda_with_mass`); neither is a hypothesis here. -/
theorem entropy_removed_sphere (R : Reg) (G M Λ b r : ℝ) (ρ D : ℝ → ℝ)
    (hM : Condition.pos M) (hJ : Derived.jacobson_G R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hρ : Condition.areal_radius R G M Λ ρ b r) (hD : Condition.shortfall R G Λ ρ D b r) :
    R.SM M (r - b) ≤ (D r - D b) / R.ringShare * R.ln2 ∧
    (D r - D b) / R.ringShare * R.ln2
      ≤ R.SM M (r - b) / Real.sqrt (min (R.fSdS G M Λ (ρ b)) (R.fSdS G M Λ (ρ r))) ∧
    R.SM M (r - b) = R.SM M r - R.SM M b ∧
    R.SM M r = 2 * R.pi * R.n r * R.α M ∧
    R.SM M r = 2 * G * M / (R.c ^ 2 * r) * (R.Ns r * R.ln2) ∧
    R.SM M R.RL = R.L * R.α M := by
  obtain ⟨hbr, hρb, hgeo⟩ := hρ
  have hΛ : 0 ≤ Λ := by
    rw [(R.deSitter G Λ).1 hdS]; have := R.RL_pos; positivity
  -- the radius grows outward: `dρ/ds = √f ≥ 0`
  have hmono : MonotoneOn ρ (Set.Icc b r) := by
    have hcont : ContinuousOn ρ (Set.Icc b r) := fun s hs =>
      (hgeo s hs).2.continuousAt.continuousWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc b r) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs =>
        (hgeo s (Set.Ioo_subset_Icc_self hs)).2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hgeo s (Set.Ioo_subset_Icc_self hs)).2.deriv]
      exact Real.sqrt_nonneg _
  have hb : b ∈ Set.Icc b r := ⟨le_rfl, hbr.le⟩
  have hr : r ∈ Set.Icc b r := ⟨hbr.le, le_rfl⟩
  have hρ' : ∀ s ∈ Set.Icc b r, ρ b ≤ ρ s ∧ ρ s ≤ ρ r := fun s hs =>
    ⟨hmono hb hs hs.1, hmono hs hr hs.2⟩
  -- the sphere's area `4πρ²` grows at the rate `8πρ√f`, `areaRate`
  have harea : ∀ s ∈ Set.Icc b r,
      deriv (fun t => 4 * R.pi * ρ t ^ 2) s = R.areaRate G M Λ (ρ s) := by
    intro s hs
    have h2 := (hgeo s hs).2.mul (hgeo s hs).2
    have h : HasDerivAt (fun t => 4 * R.pi * ρ t ^ 2)
        (4 * R.pi * (Real.sqrt (R.fSdS G M Λ (ρ s)) * ρ s + ρ s * Real.sqrt (R.fSdS G M Λ (ρ s))))
        s := by
      convert h2.const_mul (4 * R.pi) using 1
      funext t; simp only [Pi.mul_apply]; ring
    rw [h.deriv]
    unfold Reg.areaRate
    ring
  have hD' : ∀ s ∈ Set.Icc b r,
      HasDerivAt D (R.areaRate G 0 Λ (ρ s) - R.areaRate G M Λ (ρ s)) s := by
    intro s hs
    rw [← harea s hs]; exact hD s hs
  obtain ⟨h1, h2, h3⟩ := R.shortfall_removes G M Λ b r ρ D hbr hJ (le_of_lt hM) hΛ hρb hρ'
    (hgeo b hb).1 (hgeo r hr).1 hD'
  exact ⟨h1, h2, h3, R.SM_in_cells M r, R.removed_fraction G M r hJ,
    (R.removed_rings G M r hJ).2.2⟩

/-- **The step to `S_M(r) = 2πnα`, bounded** (Sec. III.C): the entropy the mass removes between the
body's surface `b` and `r`, `(D(r) − D(b))` at one bit per ring's share, exceeds `S_M(r − b)` by
at most the fraction `1/√f_min − 1` of it, with `f_min` the smaller value of the metric function
at the two ends, which is first order in `GM/c²ρ(b)` and in `ρ(r)²/R_Λ²`: the error of the paper's
first-order statement, as `G_leading_order` bounds that of `Approx.count_density`.  Sources: as
`entropy_removed_sphere`. -/
theorem entropy_removed_leading_order (R : Reg) (G M Λ b r : ℝ) (ρ D : ℝ → ℝ)
    (hM : Condition.pos M) (hJ : Derived.jacobson_G R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hρ : Condition.areal_radius R G M Λ ρ b r) (hD : Condition.shortfall R G Λ ρ D b r) :
    0 ≤ (D r - D b) / R.ringShare * R.ln2 - R.SM M (r - b) ∧
    (D r - D b) / R.ringShare * R.ln2 - R.SM M (r - b)
      ≤ R.SM M (r - b) * (1 / Real.sqrt (min (R.fSdS G M Λ (ρ b)) (R.fSdS G M Λ (ρ r))) - 1) := by
  obtain ⟨h1, h2, -⟩ := entropy_removed_sphere R G M Λ b r ρ D hM hJ hdS hρ hD
  refine ⟨by linarith, ?_⟩
  have : R.SM M (r - b) * (1 / Real.sqrt (min (R.fSdS G M Λ (ρ b)) (R.fSdS G M Λ (ρ r))) - 1)
      = R.SM M (r - b) / Real.sqrt (min (R.fSdS G M Λ (ρ b)) (R.fSdS G M Λ (ρ r)))
        - R.SM M (r - b) := by ring
  rw [this]; linarith

/-- **`GΛ` and `Λ`** (Sec. IV.D): `GΛ = 12πc³/(ℏL² ln 2)` and `Λ = 12π²/(L²ℓ_c²)`.  Sources: `G`
and the horizon at `R_Λ` (`Derived`). -/
theorem G_Lambda (R : Reg) (G Λ : ℝ) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) :
    G * Λ = 12 * R.pi * R.c ^ 3 / (R.ℏ * R.L ^ 2 * R.ln2) ∧
    Λ = 12 * R.pi ^ 2 / (R.L ^ 2 * R.ℓc ^ 2) :=
  R.G_Lambda G Λ hJ hdS

/-- **The vacuum's energy density** (Sec. IV.D): `ρ_Λ = 3π²ρ_c ln 2/(2L²) = Λc⁴/(8πG)`.  The first
part writes `ρ_Λ` in the cell's units by its definition and takes no premise.  Sources: `G` from
Jacobson's step with the count, and the horizon at `R_Λ` (`Derived`). -/
theorem vacuum_density (R : Reg) (G Λ : ℝ) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) :
    R.ρΛ = 3 * R.pi ^ 2 * R.ρc * R.ln2 / (2 * R.L ^ 2) ∧
    R.ρΛ = Λ * R.c ^ 4 / (8 * R.pi * G) :=
  R.ρΛ_eq G Λ hJ hdS

/-- **The Misner–Sharp and Komar energies of the horizon** (Sec. IV.D): `E_MS = E_Λ`,
`E_K = −2E_Λ`.  Sources: `G` and the horizon at `R_Λ` (`Derived`); the two energies are the
geometry's definitions (`Reg.EMS`, `Reg.EK`). -/
theorem komar_misner_sharp (R : Reg) (G Λ : ℝ) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) :
    R.EMS G Λ R.RL = R.EΛ ∧ R.EK G Λ R.RL = -2 * R.EΛ :=
  R.komar_misner_sharp G Λ hJ hdS

/-- **A black hole's horizon holds `L'²/4` bits, the quarter** (Sec. IV.D).  The second part is
arithmetic, the horizon's area `4π(2GM/c²)²` over `4ℓ_P²`, and takes no premise.  Source: `G` from
Jacobson's step with the count (`Derived.jacobson_G`). -/
theorem black_hole_quarter (R : Reg) (G M : ℝ) (hJ : Derived.jacobson_G R G) :
    (4 * R.pi * G * M / (R.c ^ 2 * R.ℓc)) ^ 2 / 4 * R.ln2
      = R.pi * (2 * G * M / R.c ^ 2) ^ 2 / R.ℓP G ^ 2 ∧
    R.pi * (2 * G * M / R.c ^ 2) ^ 2 / R.ℓP G ^ 2
      = 4 * R.pi * (2 * G * M / R.c ^ 2) ^ 2 / (4 * R.ℓP G ^ 2) :=
  R.black_hole_quarter G M hJ

/-- **The strings' mean energy is one thermal energy of the horizon, and the mean decrease of the
global phase per tick is `1/L`** (Sec. IV.E).  "A free tick multiplies every state of a string by
one factor, the same in either sense (Sec. II)" (Sec. IV.E), so a string's energy is the same for
all its states and in either sense; it differs from string to string with the mass the string
holds.  The strings' energies are
spread at the horizon's temperature and do not change (`hGibbs`), so their mean is the mean of the
Gibbs distribution at that temperature, the thermal energy `k_BT_dS` (`Law.gibbsMean_eq`,
`Carriers.string_energy`), with `I1` for the horizon of the solution without a mass, whose surface
gravity `−g(r_h)` the constant makes `a_Λ` and whose period is then the lap (`Reg.thermal_lap`): `ℏ`
over the lap time, so on average a string's global phase decreases by one radian in a lap.  By
Sec. II's definition of energy the factor of the tick of a string of energy `E` is `e^{−iEt_c/ℏ}`
(`hEs`, for the first sense).  The tick of either sense is that factor times the identity: the
field `hfree` of `Tick` makes the tick of each sense its factor on every state, for `2 ≤ L`, which
Postulate 2's fourth clause gives (`Qubit.Tick.eq_smul_one`, `Horizon.four_le`), and the field
`hdir` makes the factor of the other sense the same (`Qubit.Tick.factor_eq`).  So the strings'
ticks are factors `e^{−iφ}` with `φ = Et_c/ℏ` for each string, the third part: each tick decreases
the global phase by `φ`, and the `φ` have the mean
`1/L`.  A factor fixes `φ` only up to whole turns; the statement names the `φ` that Sec. II's
definition of energy gives each string's energy.  The energy adds no state.  The heat of a
string, the horizon's temperature times its one bit, is `ln 2` of the mean energy and equals the
vacuum's energy per string of the horizon (`Reg.string_split`, `Reg.vacuum_per_string`); the
rest, `1 − ln 2`, is matter.  Sources: the strings' energies spread at the horizon's temperature,
and the horizon of the solution without a mass thermal at the temperature of its period
(thermodynamics); the strings' energies by Sec. II's definition of energy (Postulate 1 with Sec.
II's definitions); the constant `Λ = 3/R_Λ²` (`Derived`); the tick of each string (the structure
`Tick`: `hfree` for the factor on every state, `hdir` for the same factor in either sense, in the
third part); Postulate 2's fourth clause, which gives `2 ≤ L` (the structure `Horizon`,
`Horizon.four_le`); and the conditions: `r_h` the radius of that horizon. -/
theorem string_energy (H : Horizon L) (R : Reg) (G Λ rh T : ℝ)
    (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) (I1 : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) T)
    (τ : H.Loop → Qubit.Tick L) (Es : H.Loop → ℝ) (above : ℝ → ℝ)
    (hGibbs : Thermo.energies_thermal R T ((∑ l, Es l) / Fintype.card H.Loop) above)
    (hEs : P1.string_energies H R τ Es) :
    (∑ l, Es l) / Fintype.card H.Loop = R.kB * T ∧
    (∑ l, Es l) / Fintype.card H.Loop = R.ℏ / (R.L * R.tc) ∧
    (∃ φ : H.Loop → ℝ, (∀ l, φ l = Es l * R.tc / R.ℏ) ∧
      (∀ l σ, (τ l).U σ = Complex.exp (-((φ l : ℝ) : ℂ) * Complex.I) • (1 : Qubit.Op)) ∧
      (∑ l, φ l) / Fintype.card H.Loop = 1 / R.L) ∧
    R.ln2 * (R.kB * T) = R.EΛ / R.Rhor ∧ 0 < (1 - R.ln2) * (R.kB * T) := by
  have hL2 : 2 ≤ L := by have := H.four_le; omega
  have I1' := R.thermal_lap G Λ rh T hdS hrh.1 hrh.2 I1
  have hE : (∑ l, Es l) / Fintype.card H.Loop = R.kB * T := R.string_energy _ T hGibbs.1 I1'
  refine ⟨hE, hE.trans I1', ⟨fun l => Es l * R.tc / R.ℏ, fun _ => rfl,
    fun l σ => ?_, ?_⟩,
    (R.string_split T (R.kB * T) I1' rfl).1, (R.string_split T (R.kB * T) I1' rfl).2.2⟩
  · -- the tick of either sense is the factor of the first times the identity
    rw [(τ l).eq_smul_one hL2 σ]
    cases σ
    · rw [← (τ l).factor_eq, hEs l]
    · rw [hEs l]
  reg_facts R
  have htc : R.tc ≠ 0 := by unfold Reg.tc; positivity
  have hsum : ∑ l, Es l * R.tc / R.ℏ = (∑ l, Es l) * R.tc / R.ℏ := by
    rw [Finset.sum_mul, Finset.sum_div]
  have hmean : (∑ l, Es l) * R.tc / R.ℏ / Fintype.card H.Loop
      = (∑ l, Es l) / Fintype.card H.Loop * (R.tc / R.ℏ) := by ring
  show (∑ l, Es l * R.tc / R.ℏ) / Fintype.card H.Loop = 1 / R.L
  rw [hsum, hmean, hE, I1']
  field_simp

/-- **The vacuum's share is `ln 2`** (Sec. IV.E).  The energy inside the horizon is the strings' and
nothing else's (Postulate 1's first sentence, `hin`), the strings holding `k_BT_dS` on average, the
mean of the Gibbs distribution at the horizon's temperature (`hGibbs`; `string_energy`), and the
vacuum's energy, the Misner–Sharp energy of the horizon of the solution without a mass, is
`k_BT_dS ln 2` for each of the same strings (`Reg.EMS_per_ring`, with `G` from the count's exact
density, so that no step is at leading order).  So the vacuum's share of the energy inside the
horizon is `Ω_Λ = ln 2`, which Planck's `Ω_Λ` tests (`Numerics.vacuum_share`).  Sources: Postulate
1's first sentence applied to the energy inside the horizon; the strings' energies spread at the
horizon's temperature, and the horizon thermal at the temperature of its period (thermodynamics);
`G` from the exact density and the horizon at `R_Λ` (`Derived`); Postulate 2's fourth clause,
which gives the count's `4 ≤ L` (`Horizon.four_le`); and the conditions: `R.L = L`, `r_h` the
radius of that horizon. -/
theorem vacuum_share (H : Horizon L) (R : Reg)
    (hRL : Condition.same_L R L) (G Λ rh T Ein : ℝ)
    (hJ : Derived.jacobson_G_exact R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) (I1 : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) T)
    (Es : H.Loop → ℝ) (above : ℝ → ℝ)
    (hGibbs : Thermo.energies_thermal R T ((∑ l, Es l) / Fintype.card H.Loop) above)
    (hin : P1.energy_inside_strings H Ein Es) :
    R.EMS G Λ R.RL / Ein = R.ln2 := by
  have hL : 4 ≤ L := H.four_le
  have I1' := R.thermal_lap G Λ rh T hdS hrh.1 hrh.2 I1
  have hE := R.string_energy _ T hGibbs.1 I1'
  exact R.vacuum_share H hL hRL G Λ T Ein hJ hdS I1' Es hE hin

/-- **The count's horizon is a quarter lap out** (Secs. IV.C and IV.D).  The count's horizon, `x`
cells out along a ring through the body, is the solution's, at the proper distance of its horizon
(`P2.ring_distance`); the solution puts it a quarter lap out, `πR_Λ/2 = Lℓ_c/4`
(`Reg.proper_distance`), so `x = L/4`, and a cell's weight inside that horizon, `1` inside, `1/2` on
it, `0` beyond, is the count's (`Bridge.horizonWeight_quarter`), with which every largest ring has
half its cells inside the horizon (`rings_cross_horizon`, `Horizon.Positions.horizon_weight_ring`).
Sources: the constant of the solution without a mass (`Derived`); Postulate 2's last sentence (a
ring's cells, segments of length `ℓ_c` of its geodesic, measure proper distance along it); and the
conditions: `R.L = L`, the radius of the horizon, the proper distance along a radial line. -/
theorem horizon_quarter (R : Reg) (hRL : Condition.same_L R L) (G Λ rh x : ℝ) (σ : ℝ → ℝ)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (hσ : Condition.radial_distance R G Λ rh σ) (hx : P2.ring_distance R σ rh x) :
    x = R.L / 4 ∧ ∀ d : ℕ, Bridge.horizonWeight x d = Horizon.Positions.weight (L := L) d := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  obtain ⟨hσ0, hσc, hσd⟩ := hσ
  have hx' : x * R.ℓc = σ rh := hx
  rw [hr] at hσc hσd hx'
  have hq := (R.proper_distance G Λ hdS σ hσ0 hσc hσd).2
  have hxL : x = R.L / 4 := by
    have h4 : x * R.ℓc = R.L / 4 * R.ℓc := by rw [hx', hq]; ring
    exact mul_right_cancel₀ R.ℓc_pos.ne' h4
  refine ⟨hxL, fun d => ?_⟩
  have hRL' : R.L = L := hRL
  rw [hxL, hRL']
  exact Bridge.horizonWeight_quarter d

/-- **The temperature floor** (Sec. IV.C): no observer in de Sitter space sees a temperature below
the horizon's, `E_c/L`.  Sources: the Deser–Levin temperature, with the surface gravity of the
horizon of the solution without a mass (thermodynamics on the derived solution); the constant
`Λ = 3/R_Λ²` (`Derived`), which makes that surface gravity `a_Λ` (`Reg.surface_gravity_eq`); and
the condition: `r_h` the radius of that horizon. -/
theorem temperature_floor (R : Reg) (G Λ rh a T' : ℝ) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) (hDL : Thermo.deser_levin R G Λ rh a T') :
    R.Ec / R.L ≤ R.kB * T' := by
  have h : R.kB * T' = R.ℏ / (2 * R.pi * R.c) * Real.sqrt (a ^ 2 + (-R.gSdS G 0 Λ rh) ^ 2) := hDL
  rw [R.surface_gravity_eq G Λ rh hdS hrh.1 hrh.2] at h
  exact R.temperature_floor a T' h

/-- **The temperature seen near a body lies within `E_c/L` above the Unruh temperature of the
field** (Sec. III.C: "the mean share per string is set by the Unruh temperature of the pull,
which an observer held on the sphere sees where the pull far exceeds the push and the horizon's
surface gravity").  An observer held at the acceleration `a` sees the Deser–Levin temperature,
`k_BT′ = (ℏ/2πc)√(a² + a_Λ²)` (`hDL`, with `Reg.surface_gravity_eq` for `a_Λ`).  The statement
takes `a` to be the field of the solution at `r`, `g = GM/r² − c²r/R_Λ²`, the pull less the push
(`push`), with the pull exceeding the push (`hpp`).  `T_N` is the Unruh temperature of the pull,
`k_BT_N = (ℏ/2πc)(GM/r²)` (`I1N`, as `temperature_led` takes it at `g_N`).  It takes the
Deser–Levin temperature of the solution without a mass at the acceleration of the field of the
solution about the mass.  The statement is a two-sided bound: `k_BT′` lies strictly between the
Unruh energy of the field, `k_BT_N − (ℏ/2πc)(c²r/R_Λ²)`, and that energy plus the horizon's
`E_c/L = (ℏ/2πc)a_Λ`.  So the temperature seen lies within the horizon's temperature above the
Unruh temperature of the field; where the push and the horizon's temperature are small beside the
pull's, it is the Unruh temperature of the pull to within them.  The statement does not show
that the observer is held at the field of the solution, which it takes, nor that the mean share
per string is set by `T_N`, which is `newton`; it gives no figure for the push or the horizon at
a given radius.  Sources: the Deser–Levin temperature, with the surface gravity of the horizon of
the solution without a mass, and the horizon thermal at the pull (thermodynamics); the constant
`Λ = 3/R_Λ²` (`Derived`), which makes the field the pull less the push and the surface gravity
`a_Λ`; and the conditions: `r_h` the radius of that horizon, the pull exceeds the push. -/
theorem temperature_near_body (R : Reg) (G M Λ r rh T' TN : ℝ)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (hpp : Condition.pos (G * M / r ^ 2 - R.c ^ 2 * r / R.RL ^ 2))
    (hDL : Thermo.deser_levin R G Λ rh (R.gSdS G M Λ r) T')
    (I1N : Thermo.horizon_thermal R (G * M / r ^ 2) TN) :
    R.kB * TN - R.ℏ / (2 * R.pi * R.c) * (R.c ^ 2 * r / R.RL ^ 2) < R.kB * T' ∧
    R.kB * T' < R.kB * TN - R.ℏ / (2 * R.pi * R.c) * (R.c ^ 2 * r / R.RL ^ 2) + R.Ec / R.L := by
  reg_facts R
  have hRL := R.RL_pos
  have hpp' : 0 < G * M / r ^ 2 - R.c ^ 2 * r / R.RL ^ 2 := hpp
  have hr0 : r ≠ 0 := by rintro rfl; simp at hpp'
  have hg : R.gSdS G M Λ r = G * M / r ^ 2 - R.c ^ 2 * r / R.RL ^ 2 := by
    rw [R.gSdS_eq G M Λ r hr0, (R.deSitter G Λ).1 hdS]
    field_simp
  have hsg := R.surface_gravity_eq G Λ rh hdS hrh.1 hrh.2
  have haΛ : 0 < R.aΛ := by unfold Reg.aΛ; positivity
  have h1 : R.kB * T' = R.ℏ / (2 * R.pi * R.c) *
      Real.sqrt ((G * M / r ^ 2 - R.c ^ 2 * r / R.RL ^ 2) ^ 2 + R.aΛ ^ 2) := by
    have h : R.kB * T' =
        R.ℏ / (2 * R.pi * R.c) * Real.sqrt ((R.gSdS G M Λ r) ^ 2 + (-R.gSdS G 0 Λ rh) ^ 2) := hDL
    rwa [hsg, hg] at h
  have h3 : R.kB * TN = R.ℏ / (2 * R.pi * R.c) * (G * M / r ^ 2) := by
    have h : R.kB * TN = R.ℏ / (R.La (G * M / r ^ 2) * R.tc) := I1N
    rw [h]; unfold Reg.La Reg.tc
    rcases eq_or_ne (G * M / r ^ 2) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
  have hfl : R.Ec / R.L = R.ℏ / (2 * R.pi * R.c) * R.aΛ := by
    unfold Reg.Ec Reg.aΛ Reg.RL; field_simp
  have hk : 0 < R.ℏ / (2 * R.pi * R.c) := by positivity
  rw [h1, h3, hfl]
  constructor
  · rw [← mul_sub]
    apply mul_lt_mul_of_pos_left _ hk
    rw [Real.lt_sqrt hpp'.le]
    nlinarith
  · rw [← mul_sub, ← mul_add]
    apply mul_lt_mul_of_pos_left _ hk
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith

/-- **The equation of state** (Sec. VI): `w = −1` exactly, at every time.  Sources: the first law
for the cosmic fluid (thermodynamics), `L` and the cell constant (Postulate 1), and `c`, `ℏ`, `k_B`
the defining constants of the SI (the units), with the universe expanding (conditions). -/
theorem equation_of_state (Rt : ℝ → Reg) (hL : P1.constant_L Rt) (hℓc : P1.constant_cell Rt)
    (hconst : Units.si_constants Rt) (a : ℝ → ℝ) (adot w t : ℝ)
    (hH : Condition.expanding a adot t) (hA : Condition.scale_factor_rate a adot t)
    (first_law : Thermo.first_law Rt a w t) :
    w = -1 :=
  Reg.w_exact_in_time Rt hL hℓc hconst a adot w t hH hA first_law

/-- **The qubit ceiling** (Sec. IV.A): a random state of `N` qubits needs `2^N ≤ L`.  The string of
the last qubit lies on a ring of at most `L` cells (Postulate 1, `hL`), and each cell is paired
with a joint outcome of the other qubits (`e`).  In a random state every joint outcome occurs,
with either value of the last qubit's bit (`hrandom`).  A joint outcome that occurs is the outcome
at a position (Postulate 1, `hout`), so the block of each of the `2^{N−1}` joint outcomes of the
other qubits has a cell that reads `1` and a cell that reads `−1`.  Two cells for each block give
`2^N ≤ L` (`Capacity.frac_pos_lt_one`, `Capacity.ceiling_by_outcome`).  The bound holds for every
state in which all `2^N` joint outcomes occur.  Sources: three sentences of Postulate 1, "No ring
has more than `L` cells" (`hL`), and "The bits are the possible outcomes of one measurement of
the qubit" with "Any two qubits can be measured jointly", which Sec. IV.A reads together
(`hout`); the conditions: `1 ≤ N` and the random state. -/
theorem ceiling {Cell : Type*} [Fintype Cell] (N L : ℕ) (hN : Condition.one_le N)
    (hL : P1.ring_cells Cell L) (e : Cell → Fin (2 ^ (N - 1))) (b : Cell → Bool)
    (pr : Fin (2 ^ (N - 1)) → Bool → ℝ) (hout : P1.outcomes_at_positions pr e b)
    (hrandom : Condition.random_state pr) : 2 ^ N ≤ L :=
  (Capacity.ceiling_by_outcome N (Fintype.card Cell) hN rfl e b fun k => by
    obtain ⟨x, hx, hbx⟩ := hout k true (hrandom k true)
    obtain ⟨y, hy, hby⟩ := hout k false (hrandom k false)
    exact Capacity.frac_pos_lt_one b _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hbx
      (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩) hby).trans hL

/-- **The ceiling in terms of `G` and `Λ`** (Sec. I: "The qubit ceiling, which needs no input
from gravity, must find the same `L`"; Sec. III.C: "the largest ring ties `G` to `L` and to `Λ`
(Sec. IV.D), and the same `L` caps a quantum computer (Sec. IV.A)").  On the hypotheses of
`ceiling`, a random state of `N` qubits on a ring of at most `L` cells, and those of `G_Lambda`,
`GΛ = 12πc³/(ℏL² ln 2)`, the ceiling reads `2^N ≤ √(12πc³/(ℏGΛ ln 2))`: the number that caps a
random state is the number that the measured `G` and `Λ` fix.  The statement takes the one `L` of
Postulate 1 for both: the natural number that bounds the cells of the qubit's ring is the
register's `R.L` (`hRL`, `Condition.same_L`).  The ceiling itself needs no input from gravity;
`G` and `Λ` enter only through `hJ` and `hdS`, which fix `GΛ` by `R.L`.  The statement does not
take `1 ≤ N`, which `ceiling` takes: at `N = 0` the bound `1 ≤ L` holds, since by `hout` an outcome
of the random state is shown at a cell.  At `N = 0` the hypotheses, by `2^(0−1) = 1`, are those of
one qubit.  It does not state the figure `N_max = 204`, which `Numerics.nmax_cos` certifies for
`L_cos`.  Sources: as `ceiling`, Postulate 1's "No ring has more than `L` cells" (`hL`) and its
sentences on the bits as outcomes and the joint measurement (`hout`); as `G_Lambda`, `G` from
Jacobson's step with the count and the horizon at `R_Λ` (`Derived`); the conditions: the random
state and `R.L = L`. -/
theorem ceiling_from_G_Lambda {Cell : Type*} [Fintype Cell] (R : Reg) (G Λ : ℝ) (N L : ℕ)
    (hL : P1.ring_cells Cell L) (e : Cell → Fin (2 ^ (N - 1))) (b : Cell → Bool)
    (pr : Fin (2 ^ (N - 1)) → Bool → ℝ) (hout : P1.outcomes_at_positions pr e b)
    (hrandom : Condition.random_state pr) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) (hRL : Condition.same_L R L) :
    (2 : ℝ) ^ N ≤ Real.sqrt (12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2)) := by
  have hRL' : R.L = L := hRL
  have h1 : (2 : ℝ) ^ N ≤ R.L := by
    rw [hRL']
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      obtain ⟨x, -, -⟩ := hout 0 true (hrandom 0 true)
      have hc : 1 ≤ Fintype.card Cell := Fintype.card_pos_iff.2 ⟨x⟩
      have : 1 ≤ L := hc.trans hL
      rw [pow_zero]
      exact_mod_cast this
    · exact_mod_cast ceiling N L hpos hL e b pr hout hrandom
  have h2 : 12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2) = R.L ^ 2 := by
    have hGΛ := (G_Lambda R G Λ hJ hdS).1
    reg_facts R
    have e : R.ℏ * G * Λ * R.ln2 = R.ℏ * R.ln2 * (G * Λ) := by ring
    rw [e, hGΛ]
    field_simp
  rw [h2, Real.sqrt_sq R.L_pos.le]
  exact h1

/-- **Einstein's equations** (Sec. III, Eq. (einstein)): with `κ = 2πk_B/(ℏcη)` for the entropy
density `η` of every local horizon, there is one constant `Λ` with `R_ab − ½R g_ab + Λ g_ab = κT_ab`
at every point, with matter and without.  The density is one law, the same on every local horizon
(Postulate 2), whatever its value, provided it is positive; the count gives the value, and with it
`G` (`jacobson_G`, `jacobson_G_exact`).  Sources: Postulate 2's two clauses on laws, for the entropy
density; Jacobson's step at every point (`Derived`, `jacobson_step`); the first law for every
observer (thermodynamics); the contracted Bianchi identity (Lorentzian geometry); and the
conditions: a cell on a ring, where the density is read, and the density positive.  It takes the
register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem einstein {H : Horizon L} (R : Reg) (η : H.Cell → H.Loop → ℝ)
    (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (hη : Condition.pos (η x₀ l₀))
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M) (hfirst : Thermo.first_law_local M)
    (hbianchi : Geometry.bianchi M) :
    ∃ Λ, Einstein.FieldEquations M (2 * R.pi * R.kB / (R.ℏ * R.c * η x₀ l₀)) Λ :=
  Einstein.einstein_equations M _ (hcl _ (show (0 : ℝ) < η x₀ l₀ from hη).ne'
    (Symmetry.one_density η hsym hdir h₀ (η x₀ l₀) rfl)) hfirst (hbianchi _)

/-- **Matter moves on geodesics** (Sec. III): where matter moves as dust, its acceleration is zero.
Sources: the first law for every observer (thermodynamics); the Leibniz rule for the flow
(Lorentzian geometry); and the condition: matter moving as dust. -/
theorem matter_geodesic (M : Einstein.Spacetime) (p : M.Pt) (u A : Fin 4 → ℝ) (ρ : ℝ)
    (hdust : Condition.dust_flow M p u ρ) (hfirst : Thermo.first_law_local M)
    (hleib : Geometry.leibniz M p u A) : A = 0 := by
  obtain ⟨hu, hρ, hT⟩ := hdust
  obtain ⟨D, hD⟩ := hleib.1 ρ hT
  exact Einstein.flow_geodesic hu hρ hD hleib.2 (Einstein.eq_zero_of_timelike _ (hfirst p))

/-- **Light moves on null geodesics** (Sec. III): where light passes, the direction `k` of its ray
is null (restated from the premise), and, for light whose energy moves with it along its ray, its
change along the ray is a multiple of `k` itself, so the rays are null geodesics.
Its stress tensor is `ρ k_a k_b` (`Einstein.null_dust_of_current`, from the energy current along
the ray for every observer), and the first law makes the rays geodesics (`Einstein.null_geodesic`).
Sources: light crossing a cell in one tick in every direction (Postulate 1, with Postulate 2's last
sentence; `P1.light`); the first law for every observer (thermodynamics); the Leibniz rule for the
flow (Lorentzian geometry); and the condition: light whose energy moves with it along its ray, for
every observer (`Condition.light_flow`), the case the result treats, as `matter_geodesic` treats
dust. -/
theorem light_rays (M : Einstein.Spacetime) (p : M.Pt) (k A : Fin 4 → ℝ)
    (hlight : P1.light k) (hflow : Condition.light_flow M p k) (hfirst : Thermo.first_law_local M)
    (hleib : Geometry.leibniz M p k A) :
    Einstein.IsNull k ∧ ∃ l : ℝ, A = l • Matrix.mulVec Einstein.eta k := by
  obtain ⟨hnull, hk⟩ := hlight
  obtain ⟨hT0, hcur⟩ := hflow
  refine ⟨hnull, ?_⟩
  obtain ⟨ρ, hρ⟩ := Einstein.null_dust_of_current (Einstein.symmPart_isSymm _)
    (Einstein.eta_mulVec_ne_zero hk) fun u hu => (hcur u hu).imp fun _ hs => hs
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact hT0 (by rw [hρ, zero_smul])
  obtain ⟨D, hD⟩ := hleib.1 ρ hρ
  exact ⟨_, Einstein.null_geodesic hρ0 hD (Einstein.eq_zero_of_timelike _ (hfirst p))⟩

/-- **The rotation curve: `v² = gr` on circular orbits** (Sec. IV.C): the bodies on the circular
orbits about a galaxy move as dust, so on geodesics (`Einstein.flow_geodesic`); in a static weak
field `g r` toward the center, a body on a geodesic has the acceleration of the field; and on a
circle of radius `r` at the speed `v` that acceleration is `v²/r` (`Motion.circular_speed`).
Sec. IV.C applies it with the field of Eq. (law), and in the deep regime with `g = √(a₀g_N)`
(`tully_fisher`).  Sources: the first law for every observer (thermodynamics); the Leibniz rule for
the flow and the Newtonian limit of geodesic motion (Lorentzian geometry); and the conditions: the
bodies move as dust on circular orbits. -/
theorem rotation_curve (M : Einstein.Spacetime) (wl : ℝ → ℝ → M.Pt)
    (u A : ℝ → ℝ → Fin 4 → ℝ) (ρ : ℝ → ℝ → ℝ) (hdust : Condition.dust_orbits M wl u ρ)
    (hfirst : Thermo.first_law_local M) (hleib : Geometry.leibniz_orbits M wl u A)
    (g : ℝ → ℝ) (x : ℝ → ℝ → ℝ × ℝ) (v : ℝ → ℝ) (horbit : Condition.circular_orbits x v)
    (hmotion : Geometry.newtonian_motion A x g) :
    Derived.circular_speeds g v := by
  intro r hr
  have hA : ∀ t, A r t = 0 := fun t => by
    obtain ⟨hu, hρ, hT⟩ := hdust r t
    obtain ⟨D, hD⟩ := (hleib r t).1 (ρ r t) hT
    exact Einstein.flow_geodesic hu hρ hD (hleib r t).2
      (Einstein.eq_zero_of_timelike _ (hfirst (wl r t)))
  have hacc := hmotion r hr hA
  rw [horbit r] at hacc
  exact Motion.circular_speed hr hacc

/-- **The solution about a body at rest is Schwarzschild–de Sitter** (Secs. III, IV.B and IV.D): between
the radii `a` and `b` about a spherical body at rest, alone, with Schwarzschild's time,
`e^{2α} = e^{−2β} = f(r) = 1 − 2GM/c²r − Λr²/3`, with `Λ` the constant of Einstein's equations and
`M` the mass that Newton's law reads off far from the body, where the potential `c²(f − 1)/2` is
`−GM/r`; the value of the entropy density does not enter, since there is no matter there, only
that it is positive.  Einstein's equations (`einstein`) without matter outside the body are the vacuum
equations, which for the static, spherically symmetric metric `Schwarzschild.static_vacuum`
solves.  Sources: those of `einstein`; the static, spherically symmetric solution about a body at
rest, with the curvature of its metric (Lorentzian geometry); and the conditions: the density
positive, no matter between `a > 0` and `b`, Schwarzschild's unit of time, `G > 0`.  It takes the
register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem schwarzschild_deSitter {H : Horizon L} (R : Reg)
    (η : H.Cell → H.Loop → ℝ) (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀) (hη : Condition.pos (η x₀ l₀))
    (M : Einstein.Spacetime) (hcl : Derived.clausius H R η M) (hfirst : Thermo.first_law_local M)
    (hbianchi : Geometry.bianchi M) (pt : ℝ → M.Pt) (α β : ℝ → ℝ) (a b : ℝ) (ha : Condition.pos a)
    (hss : Geometry.static_spherical M pt α β a b) (hempty : Condition.empty_outside M pt a b)
    (htime : Condition.schwarzschild_time α β a b) (G : ℝ) (hG : Condition.pos G) :
    ∃ Λ Mb : ℝ, Derived.schwarzschild_deSitter R G Mb Λ α β a b := by
  obtain ⟨Λ, hE⟩ := Einstein.einstein_equations M _
    (hcl _ (show (0 : ℝ) < η x₀ l₀ from hη).ne' (Symmetry.one_density η hsym hdir h₀ (η x₀ l₀) rfl))
    hfirst (hbianchi _)
  have hV := Einstein.vacuum_of_field_equations M _ Λ hE {p | ∃ r ∈ Set.Ioo a b, p = pt r}
    (by rintro p ⟨r, hr, rfl⟩; exact hempty r hr)
  have hric : ∀ r ∈ Set.Ioo a b, Schwarzschild.ricSS α β r = Λ • Einstein.eta := fun r hr => by
    rw [← (hss r hr).2.2]; exact hV (pt r) ⟨r, hr, rfl⟩
  obtain ⟨m, c₀, hsol⟩ := Schwarzschild.static_vacuum ha (fun r hr => (hss r hr).1)
    (fun r hr => (hss r hr).2.1) hric
  obtain ⟨r₀, hr₀, h0⟩ := htime
  have hc₀ : c₀ = 0 := by rw [← (hsol r₀ hr₀).1, h0]
  have hc := R.c_pos
  have hG0 : (0 : ℝ) < G := hG
  refine ⟨Λ, R.c ^ 2 * m / G, fun r hr => ?_⟩
  have hr0 : 0 < r := (show (0 : ℝ) < a from ha).trans hr.1
  have hf : R.fSdS G (R.c ^ 2 * m / G) Λ r = 1 - 2 * m / r - Λ * r ^ 2 / 3 := by
    unfold Register.Reg.fSdS
    field_simp
  obtain ⟨hsum, hβ⟩ := hsol r hr
  refine ⟨?_, by rw [hf, hβ]⟩
  rw [Schwarzschild.time_part hsum, hc₀, hf, hβ]
  simp

/-- **A mass at rest leaves `Λ` unchanged** (Secs. IV.C–IV.D): along a family of solutions about a
body at rest, alone, whose mass grows from zero, each Schwarzschild–de Sitter with its own constant
`Λ s` (`schwarzschild_deSitter`), the Clausius relation on the observer's cosmological horizon keeps
`Λ` at the value of the solution without a mass, `3/R_Λ²` (`Reg.lambda_with_mass`); the field about
the body is then the pull of the mass less the push of the ring's content, `GM/r² − c²r/R_Λ²`.
The relation takes all the energy that crosses the horizon as heat: with `Λ` free the geometry
gives `d(Mc²) = −T dS + V dP` (`Reg.first_law_extended`), so it holds exactly when the work `V dP`
is zero, that is when `dΛ = 0` (`Reg.clausius_iff`).
The entropy density `η₀` of the horizons is free, so the result holds with the count's density at
leading order (`jacobson_G`) and exactly (`jacobson_G_exact`).  Sources: Jacobson's `G` for the
density `η₀` (`jacobson_G_density`) and the constant of the solution without a mass (`Derived`);
the cosmological horizon thermal at the temperature of its period, and the Clausius relation on it
with the same density (thermodynamics); and the conditions: the density positive, the family of
bodies at rest, and `s` one of them. -/
theorem lambda_with_mass (R : Reg) (G η₀ : ℝ) (M Λ r T : ℝ → ℝ) (s₁ : ℝ)
    (hη₀ : Condition.pos η₀) (hJ : Derived.jacobson_G_density R G η₀)
    (hdS : Derived.deSitter_horizon R G (Λ 0))
    (hfam : Condition.body_family R G M Λ r s₁)
    (I1 : Thermo.horizon_thermal_family R G M Λ r T s₁)
    (hcl : Thermo.horizon_clausius R η₀ M r T s₁) (s : ℝ) (hs : Condition.member s s₁) :
    Derived.deSitter_horizon R G (Λ s) ∧
      ∀ x, 0 < x → R.gSdS G (M s) (Λ s) x = G * M s / x ^ 2 - R.c ^ 2 * x / R.RL ^ 2 := by
  obtain ⟨-, hcont, hfam'⟩ := hfam
  exact R.lambda_with_mass_deSitter G η₀ M Λ r T s₁ hη₀ hJ hdS hcont
    (fun s hs => ⟨(hfam' s hs).1, (hfam' s hs).2.1, (hfam' s hs).2.2.1⟩)
    (fun s hs => (hfam' s hs).2.2.2) I1 hcl s hs

/-- **A mass draws the horizon in by `GM/c²`** (Sec. IV.C): about a body of mass `M` at rest, with
the constant `Λ = 3/R_Λ²` (`Derived.deSitter_horizon`, which `lambda_with_mass` derives for the
solution about the body), the cosmological horizon lies below `R_Λ − GM/c²` and within
`2(GM/c²)²/R_Λ` of it (`Reg.sds_outer_horizon`).  Sources: the constant (`Derived`); and the
conditions: `GM/c² > 0`, and the mass small, `13GM/c² < R_Λ`. -/
theorem horizon_drawn_in (R : Reg) (G M Λ : ℝ) (hΛ : Derived.deSitter_horizon R G Λ)
    (hε : Condition.pos (G * M / R.c ^ 2)) (h13 : Condition.small_mass R G M) :
    (∃ r ∈ Set.Ioo (R.RL - G * M / R.c ^ 2 - 2 * (G * M / R.c ^ 2) ^ 2 / R.RL)
        (R.RL - G * M / R.c ^ 2), R.fSdS G M Λ r = 0) ∧
      ∀ r, R.RL - G * M / R.c ^ 2 ≤ r → R.fSdS G M Λ r < 0 :=
  R.sds_outer_horizon G M Λ hΛ hε h13

/-- **The circle of a black hole's horizon is shorter than a largest ring** (Sec. IV.D: "The
solution with a mass, Schwarzschild–de Sitter, has at its horizons circles shorter than a largest
ring: the great circles of the cosmological horizon, of `L_M = L − 2α/ln 2` cells (Sec. IV.C),
and, for a black hole, of its own horizon, of `L′ = 4πGM/c²ℓ_c` cells").  About a body of mass
`M` at rest, with the constant `Λ = 3/R_Λ²` (`Derived.deSitter_horizon`), `GM/c² > 0` and
`13GM/c² < R_Λ`, the solution has a horizon at a radius `r` (`Reg.sds_inner_horizon`, a zero of
`f`) whose circle is shorter than a largest ring, `2πr < Lℓ_c` (with `R_Λ = Lℓ_c/2π`), and whose
length in cells `2πr/ℓ_c` lies above `L′ = 4πGM/c²ℓ_c` and below `L′(1 + 8m²/R_Λ²)`, with
`m = GM/c²`.  So the circle has `L′` cells to relative order `m²/R_Λ²`.  The statement takes a
zero of `f` as the horizon, as `horizon_drawn_in` does; it does not state that the surface at
that radius is a null surface, nor that the circle is a geodesic, nor whether such circles are
rings.  It takes the metric function `fSdS` of the solution, which `Main.schwarzschild_deSitter`
derives, without that result as a binder, as `horizon_drawn_in` does.  It does not state that no
zero of `f` lies below `r` (`Reg.sds_inner_horizon` states `f < 0` on `(0, 2m]`), nor that `L′`
is a whole number.  The cosmological horizon's circles, of `L_M` cells, are `horizon_drawn_in`
and the count of Sec. IV.C.  Sources: the constant (`Derived`); and the conditions:
`GM/c² > 0`, and the mass small, `13GM/c² < R_Λ`. -/
theorem black_hole_circle (R : Reg) (G M Λ : ℝ) (hΛ : Derived.deSitter_horizon R G Λ)
    (hε : Condition.pos (G * M / R.c ^ 2)) (h13 : Condition.small_mass R G M) :
    ∃ r, R.fSdS G M Λ r = 0 ∧ 2 * R.pi * r < R.L * R.ℓc ∧
      4 * R.pi * G * M / (R.c ^ 2 * R.ℓc) < 2 * R.pi * r / R.ℓc ∧
      2 * R.pi * r / R.ℓc
        < 4 * R.pi * G * M / (R.c ^ 2 * R.ℓc) * (1 + 8 * (G * M / R.c ^ 2) ^ 2 / R.RL ^ 2) := by
  have hε' : 0 < G * M / R.c ^ 2 := hε
  have h13' : 13 * (G * M / R.c ^ 2) < R.RL := h13
  obtain ⟨⟨r, ⟨hr1, hr2⟩, hr0⟩, -⟩ := R.sds_inner_horizon G M Λ hΛ hε' h13'
  have hRL := R.RL_pos
  reg_facts R
  have hδ : 16 * (G * M / R.c ^ 2) ^ 3 / R.RL ^ 2 < G * M / R.c ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 169 * (G * M / R.c ^ 2) ^ 2 < R.RL ^ 2 := by nlinarith
    nlinarith
  have hrRL : r < R.RL := by linarith
  have hLl : R.L * R.ℓc = 2 * R.pi * R.RL := by unfold Reg.RL; field_simp
  have hL' : 4 * R.pi * G * M / (R.c ^ 2 * R.ℓc) = 2 * R.pi * (2 * (G * M / R.c ^ 2)) / R.ℓc := by
    field_simp
    ring
  have hU : 4 * R.pi * G * M / (R.c ^ 2 * R.ℓc) * (1 + 8 * (G * M / R.c ^ 2) ^ 2 / R.RL ^ 2)
      = 2 * R.pi * (2 * (G * M / R.c ^ 2) + 16 * (G * M / R.c ^ 2) ^ 3 / R.RL ^ 2) / R.ℓc := by
    field_simp
    ring
  refine ⟨r, hr0, ?_, ?_, ?_⟩
  · rw [hLl]
    exact mul_lt_mul_of_pos_left hrRL (by positivity)
  · rw [hL']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr1 (by positivity)) R.ℓc_pos
  · rw [hU]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr2 (by positivity)) R.ℓc_pos

/-- **A register with an `L` in Planck's band** (Sec. II): a register with Postulate 2's incidence
and the maps of its clause that no cell differs from another exists for `L = 2(52289¹³ + 1) = 4.36882 × 10⁶¹`, and
this `L` lies between the least and the greatest `L_cos` over the box of Planck's
`H₀ = 67.4 ± 0.5 km/s/Mpc` and `Ω_Λ = 0.685 ± 0.007` (`Numerics.Lof_box`,
`Numerics.witness_in_band`).  `52289` is prime, so `L/2 − 1 = 52289¹³` is a prime power, and
Singer's theorem gives the register (`Singer.homogeneous_register_of_prime_power`).  It is one
example among many: near `L_cos`, `L/2 − 1` is prime for about one even `L` in `141`, so about
`4 × 10⁵⁷` allowed values lie in the band, by Dusart's bounds on the number of primes, which the
files do not prove; `Numerics.prime_density_figures` certifies the paper's figures `141` and
`3 × 10⁵⁷` from `L_cos`.  Sources: Postulate 2's clauses on incidence and its clause that no cell
differs from another, as the structures `Horizon` and `Horizon.Positions` carry them, with the maps
of `Horizon.Symmetry` in `Horizon.Homogeneous`: the result is that a register which meets them
exists.  The rest is mathematics, with the inputs of Appendix A (`c`, `ℏ`, `G`, and Planck's `H₀`
and `Ω_Λ` with their errors). -/
theorem register_in_band :
    (∃ H : Horizon (2 * (52289 ^ 13 + 1)), Nonempty H.Positions ∧ H.Homogeneous) ∧
    Numerics.LcosMin < ((2 * (52289 ^ 13 + 1) : ℕ) : ℝ) ∧
      ((2 * (52289 ^ 13 + 1) : ℕ) : ℝ) < Numerics.LcosMax := by
  have : Fact (Nat.Prime 52289) := ⟨Numerics.witness_in_band.1⟩
  obtain ⟨H, hP, hhom, -⟩ := Singer.homogeneous_register_of_prime_power 52289 13 (by norm_num)
  exact ⟨⟨H, hP, hhom⟩, Numerics.witness_in_band.2⟩

/-! ## The paper's statements restated from the sources

The statements below are made in the paper and were proved in the other files; here each is
stated with the definitions of `Sources.lean` as its only hypotheses, so that the premise ledger
covers it (the verification of 29 October: a result proved outside this file is outside the
ledger).  Each applies the theorem of the other file that proves it.  Where that theorem is
mathematics about the definitions of the files, the statement here takes the premise that makes it
a statement about the horizon, a string or the law.  The horizon's radius takes the derived
constant of the solution without a mass.  A string's room takes three sentences of Postulate 1:
no ring has more than `L` cells, and the bits as the possible outcomes with the joint
measurement, which Sec. IV.A reads together, so that a joint outcome that occurs is the outcome
at a position.  The limits of the law take the derived law. -/

/-! ### Sec. II: the register and its count -/

/-- **The clauses make the register finite** (Sec. II; the Data availability): the cells and the
rings are finite types, from the clauses with `4 ≤ L`.  The structure `Horizon` has finiteness
among its fields, so the statement as it stands here also follows from those fields.  The theorem
that the clauses force finiteness, for types not assumed finite, is `Horizon.finite_of_clauses`,
which the proof applies.  Sources: Postulate 2's clauses on incidence (the structure `Horizon`),
the fourth giving `4 ≤ L`. -/
theorem register_finite (H : Horizon L) : Finite H.Cell ∧ Finite H.Loop :=
  H.finite_cell_and_loop H.four_le

/-- **`L` is even** (Sec. II).  The result proves an even `L`, and the conclusion follows from the
clauses on incidence alone: twice the number of largest rings through a cell is `L`
(`Horizon.even_L`).  The paper's argument, that an opposite lies halfway around a ring of `L`
cells, is `Horizon.Positions.even_of_halfway`, which takes the numbering `Positions`.  Sources:
Postulate 2's clauses on incidence (the structure `Horizon`), the fourth giving `4 ≤ L`
(`Horizon.four_le`). -/
theorem register_even (H : Horizon L) : Even L := H.even_L H.four_le

open scoped Quaternion in
/-- **Two cells that are not opposite lie on exactly one largest ring** (Sec. II), Postulate 2's
second clause as the structure carries it; and **two points of the space at an instant that are not
antipodal lie on exactly one geodesic**, which Sec. II matches with it: on the three-sphere of
radius `ρ`, a closed spacelike geodesic of length `2πρ` through both exists, and any two have the
same path (Riemannian geometry, `TwoCells.geodesic_through_two`, in four dimensions).  The second
and third parts are that geometry, proved in the files, and take no premise.  Sources: the clause;
the conditions: the two cells, or the two points, neither equal nor opposite.  It takes the
register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem ring_through_two_cells (H : Horizon L) (x y : H.Cell)
    (hxy : Condition.not_opposite H x y) {ρ : ℝ} {p q : ℍ} (hpq : Condition.two_points ρ p q) :
    (∃! l : H.Loop, x ∈ H.cells l ∧ y ∈ H.cells l) ∧
    (∃ γ : Geodesic.Curve ℝ ℍ, Geodesic.IsGeodesic (ρ ^ 2) γ ∧ Geodesic.IsSpacelike γ ∧
      Geodesic.InSpace γ ∧ Geodesic.HasLength γ (2 * Real.pi * ρ) ∧
      p ∈ Set.range (fun t => (γ.pos t).2) ∧ q ∈ Set.range (fun t => (γ.pos t).2)) ∧
    ∀ γ₁ γ₂ : Geodesic.Curve ℝ ℍ,
      Geodesic.IsGeodesic (ρ ^ 2) γ₁ → Geodesic.IsSpacelike γ₁ → Geodesic.InSpace γ₁ →
      p ∈ Set.range (fun t => (γ₁.pos t).2) → q ∈ Set.range (fun t => (γ₁.pos t).2) →
      Geodesic.IsGeodesic (ρ ^ 2) γ₂ → Geodesic.IsSpacelike γ₂ → Geodesic.InSpace γ₂ →
      p ∈ Set.range (fun t => (γ₂.pos t).2) → q ∈ Set.range (fun t => (γ₂.pos t).2) →
      Set.range (fun t => (γ₁.pos t).2) = Set.range (fun t => (γ₂.pos t).2) := by
  obtain ⟨hρ, hp, hq, hqp, hqp'⟩ := hpq
  obtain ⟨h1, h2⟩ := TwoCells.geodesic_through_two (E := ℍ) hρ hp hq hqp hqp'
  exact ⟨Bridge.ring_through_two_cells H x y hxy.1 hxy.2, h1, h2⟩

/-- **The register is a finite projective plane of order `L/2 − 1`, with `R` points and `R` lines**
(Sec. II), for `L ≥ 6`: with a cell and its opposite as a point and a largest ring as a line, the
incidence clauses are those of a projective plane (`Horizon.projectivePlane`), of order
`q = L/2 − 1`, with `q² + q + 1` lines and as many points.  With the clause of Postulate 2 that
no cell differs from another, its symmetries carry any point to any other (`plane_symmetries`).
Sources: Postulate 2's clauses in the
structure; the condition `L ≥ 6`.  It takes the register, the structure `Horizon`, which carries
Postulate 2's clauses on incidence. -/
theorem projective_plane (H : Horizon L) (h6 : Condition.six_le L) :
    2 * (H.order h6 + 1) = L ∧
    Fintype.card H.Loop = H.order h6 ^ 2 + H.order h6 + 1 ∧
    Fintype.card H.Pt = Fintype.card H.Loop :=
  ⟨H.two_mul_order_add_one h6, H.card_loop_eq_order h6⟩

/-- **The plane's symmetries carry any point to any other** (Sec. II, "The count": "by the clause
of Postulate 2 that no cell differs from another, the plane must also have symmetries that carry
any point to any other").  The points of the plane are the opposite pairs of cells (`Horizon.Pt`,
`Horizon.pt`) and its lines the largest rings; every point is the point of either of its two
cells.  For any two cells `x` and `y` there are a bijection `σ` of the points and a bijection
`τ` of the rings, a symmetry of the plane: a point lies on a ring exactly when its image lies on
the ring's image, and `σ` carries the point of `x` to the point of `y`.  So some symmetry of the
plane carries any point to any other.  In the proof `σ` and `τ` are the action of the symmetry
`s` of the register that Postulate 2 gives for the two cells, `σ (pt z) = pt (s z)` and `τ` the
map of the rings of `s`; `σ` is well defined since `s` carries opposite cells to opposite cells
(`Horizon.Symmetry.cellMap_opp`).  The statement does not show that `σ` and `τ` come from a
symmetry of the register.  It takes the two cells as its objects, since a point is no object
type of the premise ledger.  The statement uses the register's part of the clause alone, that
some symmetry carries any cell to any other; it does not use the part that the symmetry leaves
every law unchanged.  It does not say which orders a plane with such symmetries can have.
Sources: Postulate 2's clause that no cell differs from another (`hsym`), for the law `f`.  It
takes the register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem plane_symmetries {H : Horizon L} {V : Type*} (f : H.Cell → H.Loop → V)
    (hsym : P2.homogeneous H f) (x y : H.Cell) :
    ∃ (σ : H.Pt ≃ H.Pt) (τ : H.Loop ≃ H.Loop),
      (∀ (l : H.Loop) (p : H.Pt), p ∈ l ↔ σ p ∈ τ l) ∧ σ (H.pt x) = H.pt y := by
  obtain ⟨s, hs, -⟩ := hsym x y
  have hrel : ∀ a b : H.Cell, H.pairSetoid a b ↔ H.pairSetoid (s.cellMap a) (s.cellMap b) := by
    intro a b
    show (b = a ∨ b = H.opp a) ↔ (s.cellMap b = s.cellMap a ∨ s.cellMap b = H.opp (s.cellMap a))
    rw [← Horizon.Symmetry.cellMap_opp, s.cellMap.injective.eq_iff, s.cellMap.injective.eq_iff]
  refine ⟨Quotient.congr s.cellMap hrel, s.loopMap, fun l p => ?_, ?_⟩
  · induction p using Quotient.inductionOn with | h z => ?_
    exact s.mem_iff l z
  · show H.pt (s.cellMap x) = H.pt y
    rw [hs]

/-- **Every ring crosses every observer's horizon, with half its cells inside** (Sec. II, Eq. (S);
the Data availability): with the horizon `L/4` cells from the observer's cell, every largest ring
crosses it, the weights of its cells sum to `L/2`, and the horizon's entropy, one bit per ring, is
`S_hor(1 − 2/L + 4/L²)` with the count's rings.  The first two parts take the structures alone,
and the third takes thermodynamics.  Sources: Postulate 2's clauses on incidence (the structure
`Horizon`), whose fourth gives `4 ≤ L` and so `L ≠ 0`, and the order of each ring's cells
(`Positions`); the thermal state of free strings, each over the string's two senses
(thermodynamics); the two senses of a string with one energy: the energy of a sense is the energy of
the factor of its tick, and the two ticks are one map by Postulate 2's clause on directions (the
field `hdir` of `Tick`), so the two energies are one (`Qubit.Tick.energy_eq`); the condition `R.L =
L`. -/
theorem rings_cross_horizon (H : Horizon L) (Pos : H.Positions) (R : Reg)
    (hRL : Condition.same_L R L) (B : H.Cell)
    (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ) (P : (H.Loop → Bool) → ℝ) (q : H.Loop → ℝ)
    (hfree : Thermo.free_strings H P q) (hq : Thermo.senses_thermal T β En q) :
    (∀ l, Pos.CrossesHorizon B l) ∧
    (∀ l : H.Loop, ∑ X ∈ H.cells l, Horizon.Positions.weight (L := L) (Pos.dist B X) = (L : ℝ) / 2) ∧
    Bridge.horizonEntropy H P = R.Shor * (1 - 2 / R.L + 4 / R.L ^ 2) := by
  have hL := H.four_le
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc, he⟩ := Bridge.horizon_counts_every_ring H R Pos hL hRL B T β En P q hfree hq
  exact ⟨hc, (Bridge.horizon_entropy_count H R Pos hL hRL B).1, he⟩

/-- **The opposite of a cell lies `L/2` steps on along every largest ring through the cell**
(Postulate 2, first clause: "Every cell has one opposite, the same cell halfway around every
largest ring through it"): the register fact behind the drawing of the rings through the
observer's cell (`P2.rings_drawn`), where, with Sec. II's cell as a place, it excludes the antipodal
quotient of the three-sphere (`Space.sphere_rings`).  Sources: Postulate 2's clauses on incidence
(the structure `Horizon`) and the positions along the rings (`Positions`); and the condition: the
cell lies on the ring. -/
theorem opposite_halfway (H : Horizon L) (Pos : H.Positions) (B : H.Cell) (l : H.Loop)
    (hB : Condition.on_ring H l B) :
    Pos.offset l B (H.opp B) = L / 2 :=
  Pos.offset_opp_self H.four_le l B hB

/-- **A free string holds one bit** (Sec. II: "By a configuration of a free string we mean the way
the shift carries its bits around the ring, one of the two senses.  We take a horizon's entropy to
count the configurations of its strings, not their bits, which are possible outcomes of a
measurement (Postulate 1).  The two senses have one energy (above), so in the horizon's thermal
state (Sec. III) either has the probability 1/2, and the string holds one bit, `k_B ln 2`.").  The
two senses have one energy (`Qubit.Tick.energy_eq`, from
the field `hdir` of `Tick`), so at every inverse temperature `β` either sense has the Gibbs weight
`1/2` among the two, the first part (`Entropy.gibbs_two_equal`), and the binary entropy of that
weight is `ln 2`, one bit, the second part.  Sources: the tick of a free string, of which the
proof takes the field `hdir` alone, Postulate 2's clause on directions (the structure `Tick`);
`free_tick_factor` adds that the factor is the factor on every state; the objects are the tick and
the energy as a function of the tick's factor, which is Sec. II's definition of energy ("A state
that one tick multiplies by `e^{−iΔ}` has energy `ℏΔ/t_c`"; `Qubit.Tick.energy`). -/
theorem string_one_bit (T : Qubit.Tick L) (En : ℂ → ℝ) :
    (∀ (β : ℝ) (σ : Bool), Entropy.gibbs (T.energy En) β σ = 1 / 2) ∧
    ∀ β : ℝ, Real.binEntropy (Entropy.gibbs (T.energy En) β true) = Real.log 2 :=
  ⟨fun β σ => Entropy.gibbs_two_equal (T.energy En) β (T.energy_eq En) σ, fun β => by
    rw [Entropy.gibbs_two_equal (T.energy En) β (T.energy_eq En) true, one_div,
      Real.binEntropy_two_inv]⟩

/-- **The horizon's radius and area in cells** (Secs. II and IV.D, Eq. (ident)): the solution
without a mass has its horizon at `R_Λ` (`hdS`), so a radius `r_h > 0` at which its metric function
vanishes (`hrh`) is that of a circle of a largest ring's length, `r_h = R_Λ = Lℓ_c/2π`, and the
horizon's area is `4πr_h² = A_hor = L²ℓ_c²/π`.  Sources: the constant of the solution without a
mass, `Λ = 3/R_Λ²` (`Derived`; `deSitter_horizon` derives it, with Postulate 2's last sentence for
the rings drawn in space among its sources); and the condition: `r_h` the radius of that
horizon. -/
theorem area_in_cells (R : Reg) (G Λ rh : ℝ) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) :
    rh = R.RL ∧ 4 * R.pi * rh ^ 2 = R.Ahor ∧
      4 * R.pi * rh ^ 2 = R.L ^ 2 * R.ℓc ^ 2 / R.pi := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hA : 4 * R.pi * rh ^ 2 = R.Ahor := by
    show 4 * R.pi * rh ^ 2 = 4 * R.pi * R.RL ^ 2
    rw [hr]
  exact ⟨hr, hA, hA.trans R.area_in_cells⟩

/-- **Eq. (Lcos)** (Sec. IV.D): `L = 2πr_h/ℓ_c`, with `r_h = √(3/Λ)` the radius of the horizon of
the solution without a mass, Eq. (ident) read backwards: the measured `Λ` and the cell give `L`,
and the horizon's radius pins the cell and `L` only through their product, `Lℓ_c = 2πr_h`.
The second part, `r_h = √(3/Λ)`, follows from the condition by the definition of the metric
function and takes no premise.  Sources: the constant of the solution without a mass (`Derived`);
and the condition: `r_h` the radius of that horizon. -/
theorem L_from_horizon (R : Reg) (G Λ rh : ℝ) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) :
    R.L = 2 * R.pi * rh / R.ℓc ∧ rh = Real.sqrt (3 / Λ) ∧ R.L * R.ℓc = 2 * R.pi * rh := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hΛ := (R.deSitter G Λ).1 hdS
  have hRL := R.RL_pos
  have e : Real.sqrt (3 / Λ) = R.RL := by
    rw [hΛ, show 3 / (3 / R.RL ^ 2) = R.RL ^ 2 by field_simp, Real.sqrt_sq hRL.le]
  refine ⟨by rw [hr]; exact R.L_from_horizon, by rw [hr, e], ?_⟩
  rw [hr]
  linarith [R.quarter_lap]

/-! ### Sec. III: temperature, heat and Newton's constant -/

/-- **The temperature of a horizon in cells, Eq. (T), and Unruh's temperature** (Secs. III.A and
III.B): a
horizon whose period is `L_a` ticks, `L_a = 2πc²/aℓ_c` for the horizon of an observer accelerating
at `a`, has `k_BT = E_c/L_a = ℏa/2πc`; and **the Clausius relation with the register's entropy,
Eq. (clausius)**: `k_BT_a ln 2 = ℏa ln 2/2πc` per ring, so the heat `δQ` adds the area
`[8ℓ_c²c/(ℏa ln 2)] δQ`, a ring's share for each bit.  Sources: the horizon thermal at the
temperature of its period (thermodynamics); the condition `a > 0`. -/
theorem temperature_in_cells (R : Reg) (a T δQ : ℝ) (ha : Condition.pos a)
    (I1 : Thermo.horizon_thermal R a T) :
    R.kB * T = R.Ec / R.La a ∧ R.kB * T * R.ln2 = R.ℏ * a * R.ln2 / (2 * R.pi * R.c) ∧
    (δQ / (R.kB * T * R.ln2)) * R.ringShare = (8 * R.ℓc ^ 2 * R.c / (R.ℏ * a * R.ln2)) * δQ := by
  have hLa : 0 < R.La a := by unfold Reg.La; reg_facts R; have : (0 : ℝ) < a := ha; positivity
  exact ⟨R.T_ring (R.La a) T hLa I1, (R.clausius a T δQ ha I1).1, (R.clausius a T δQ ha I1).2⟩

/-- **Newton's law in cells, Eq. (newton)** (Sec. III.C): `Mc² = 2N_s(r) k_BT_a ln 2`, two Landauer
energies per string at the Unruh temperature of the pull `a`, is `πn² ln 2 · ℏa/c`.  Sources: the
horizon thermal (thermodynamics); the condition `a > 0`. -/
theorem newton_in_cells (R : Reg) (a T r : ℝ) (ha : Condition.pos a)
    (I1 : Thermo.horizon_thermal R a T) :
    2 * R.Ns r * (R.kB * T * R.ln2) = R.pi * R.n r ^ 2 * R.ln2 * R.ℏ * a / R.c :=
  R.equipartition_in_cells a T r ha I1

/-- **The quarter follows for any count** (Sec. III.C): whatever entropy per unit area `η'` a count
assigns, Jacobson's `G = c³k_B/4ℏη'` makes it `k_B/4ℓ_P²`, Bekenstein and Hawking's quarter; the
count fixes the cell.  Sources: Jacobson's step for any density (`Derived`); the conditions `G > 0`,
`η' > 0`. -/
theorem quarter_any_count (R : Reg) (G η' : ℝ) (hG : Condition.pos G) (hη : Condition.pos η')
    (hJ : Derived.jacobson_G_density R G η') : η' = R.kB / (4 * R.ℓP G ^ 2) :=
  R.quarter_any_count G η' hG hη hJ

/-- **`G` and the entropy density are tied inversely** (Sec. III.C: "Without cells there is no
count, and `η` stays free"): Jacobson's coefficient gives `G · η = c³k_B/4ℏ`, so that the relation
fixes neither without a count.  Sources: `G` (`Derived`). -/
theorem G_mul_eta (R : Reg) (G : ℝ) (hJ : Derived.jacobson_G R G) :
    G * R.η = R.c ^ 3 * R.kB / (4 * R.ℏ) :=
  R.G_mul_eta G hJ

/-- **The Komar energy the mass adds is `Mc²`** (Sec. III.C, Eq. (newton)): about a body at rest
the solution is Schwarzschild–de Sitter, `e^{2α} = e^{−2β} = f` between the radii `a` and `b`
(`hsol`), and for such a metric Komar's energy inside the sphere of radius `r` is `c⁴r²f′/2G`, the
geometry's definition (`Reg.EK` is that of the solution without a mass).  That energy, less the
Komar energy of the solution without the mass at the same `Λ`, is `Mc²`, the energy that
gravitates.  The Komar energy enters as the geometry's definition, not as a hypothesis, and the
result uses the first half of `hsol`, `e^{2α} = f`.  Sources:
the solution about the body (`Derived`, `schwarzschild_deSitter`); the conditions: `a > 0`,
`G > 0`, and `r` between `a` and `b`. -/
theorem komar_mass (R : Reg) (G M Λ : ℝ) (α β : ℝ → ℝ) (a b r : ℝ) (ha : Condition.pos a)
    (hG : Condition.pos G) (hsol : Derived.schwarzschild_deSitter R G M Λ α β a b)
    (hr : Condition.between r a b) :
    R.c ^ 4 * r ^ 2 * deriv (fun x => Real.exp (2 * α x)) r / (2 * G) - R.EK G Λ r =
      M * R.c ^ 2 := by
  have hr0 : 0 < r := (show (0 : ℝ) < a from ha).trans hr.1
  have hev : (fun x => Real.exp (2 * α x)) =ᶠ[nhds r] R.fSdS G M Λ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx using (hsol x hx).1
  rw [hev.deriv_eq, ← R.komar_mass G M Λ r hr0 (ne_of_gt hG)]
  unfold Reg.EK
  ring

/-! ### Sec. IV.A: the ceiling and the coding step -/

/-- **The ceiling for strings read in step, Eq. (nmax)** (Sec. IV.A): `N` strings read in step, on
rings of at most `L` cells, need `2^N ≤ L` when every joint outcome of the `N` qubits occurs
(`hall`).  The pairing is the strings' own, their bits at each position (`Capacity.jointOutcome`,
the definition that reads "The outcome at a position is the bits there").  A joint outcome that
occurs is the outcome at a position (Postulate 1, `hout`), so each joint outcome of the first
`N − 1` strings has a position where the last string reads `1` and one where it reads `−1`.
Sources: Postulate 1's "No ring has more than `L` cells" (`hL`), and its sentence on the bits as
the possible outcomes of one measurement, with its sentence that any two qubits can be measured
jointly (`hout`); the conditions: `1 ≤ N`, and every joint outcome occurs. -/
theorem ceiling_in_step {Cell : Type*} [Fintype Cell] (N L : ℕ) (hN : Condition.one_le N)
    (hL : P1.ring_cells Cell L) (bits : Fin N → Cell → Bool)
    (pr : (Fin (N - 1) → Bool) → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr (Capacity.jointOutcome bits)
      (bits ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩))
    (hall : Condition.random_state pr) : 2 ^ N ≤ L :=
  (Capacity.ceiling_in_step N (Fintype.card Cell) hN rfl bits fun ω => by
    obtain ⟨x, hx, hbx⟩ := hout ω true (hall ω true)
    obtain ⟨y, hy, hby⟩ := hout ω false (hall ω false)
    exact Capacity.frac_pos_lt_one _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hbx
      (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩) hby).trans hL

/-- **The ceiling for logical qubits, `2^{N+1} ≤ L`** (Sec. IV.A: "that string needs `2^N` blocks
of at least two cells"): a string, on a ring of at most `L` cells, with `2^N` conditional states
to hold, each a superposition.  Each cell is paired with one of `2^N` labels (`e`), which stand
for the conditional states, and each label occurs with either value of the string's bit
(`hall`).  A label that occurs with a value of the bit is at a position with that value
(Postulate 1, `hout`), so each label has a cell that reads `1` and a cell that reads `−1`.  The
statement is `ceiling` for `N + 1` qubits, and nothing in it says that the labels are
conditional states.  That the fullest physical string of
`N` logical qubits in the surface code has `2^N` distinct conditional states is `surface_code`,
which carries the ceiling for that code.  Sources: Postulate 1's "No ring has more than `L`
cells" (`hL`), and its sentence on the bits as the possible outcomes of one measurement, with
its sentence that any two qubits can be measured jointly (`hout`); the condition: every label
occurs with either value of the bit. -/
theorem ceiling_logical {Cell : Type*} [Fintype Cell] (N L : ℕ) (hL : P1.ring_cells Cell L)
    (e : Cell → Fin (2 ^ N)) (b : Cell → Bool) (pr : Fin (2 ^ N) → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr e b) (hall : Condition.random_state pr) :
    2 ^ (N + 1) ≤ L :=
  (Capacity.ceiling_logical N (Fintype.card Cell) rfl e b fun k => by
    obtain ⟨x, hx, hbx⟩ := hout k true (hall k true)
    obtain ⟨y, hy, hby⟩ := hout k false (hall k false)
    exact Capacity.frac_pos_lt_one b _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hbx
      (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩) hby).trans hL

/-- **A block of one cell holds no superposition** (Sec. IV.A): a joint outcome `k` whose block
has one cell does not occur with both values of the string's bit.  A joint outcome that occurs is
the outcome at a position (Postulate 1, `hout`), so both values would put a `1` and a `−1` on the
block, and a block of one cell has the fraction `0` or `1` (`Capacity.one_cell_block`).  So in a
state that the register holds on blocks of one cell, a joint outcome occurs with at most one
value of the string's bit, as in a state of the Greenberger–Horne–Zeilinger type: "blocks of
fraction 0 or 1, one cell each"; such a state is held so on a string of two cells at `N ≥ 2`
(`Capacity.ghz_held`), and on any string of at least two cells at `N ≥ 3`
(`Capacity.ghz_held_long`).  Sources: Postulate 1's sentence on the bits as the possible
outcomes of one measurement, with its sentence that any two qubits can be measured jointly
(`hout`); the condition: the block has one cell. -/
theorem one_cell_block {Cell K : Type*} [Fintype Cell] [DecidableEq K] (e : Cell → K)
    (b : Cell → Bool) (pr : K → Bool → ℝ) (hout : P1.outcomes_at_positions pr e b) (k : K)
    (h : Condition.one_cell (Capacity.block e id k)) : ¬(0 < pr k true ∧ 0 < pr k false) := by
  rintro ⟨h1, h0⟩
  obtain ⟨x, hx, hbx⟩ := hout k true h1
  obtain ⟨y, hy, hby⟩ := hout k false h0
  have hf := Capacity.frac_pos_lt_one b (Capacity.block e id k)
    (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hbx
    (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩) hby
  rcases Capacity.one_cell_block b _ h with h' | h'
  · rw [h'] at hf
    exact lt_irrefl _ hf.1
  · rw [h'] at hf
    exact lt_irrefl _ hf.2

/-- **The coding step, and the room it asks** (Sec. IV.A): in a Calderbank–Shor–Steane code
holding `N` logical qubits, a physical bit, given the earlier physical bits, is fixed, balanced,
or equal or opposite to the logical bit; so a physical string has at most `2^N` conditional states
to hold, those strictly between `0` and `1`; and its string, on a ring of at most `L` cells, has
two cells for each of them (`Coding.two_mul_card_states_le`).  The first two parts are coding
theory, which needs none of the premises.  The third is the room of the paper's step: "their
strings must have room for its conditional states as well".  Each cell of the string is paired
with a reading of the earlier bits (`e`: the word of the earlier blocks and a word of the last
block, read on the positions `P`), and the reading gives the string's qubit a conditional state.
In the state that the register holds, each conditional state that is a superposition occurs with
either value of the string's bit (`hcond`).  A conditional state that occurs with a value of the
bit is at a position with that value (Postulate 1, `hout`).  So the block of each such state, the
cells whose readings give it, has a cell that reads `1` and a cell that reads `−1`
(`Coding.shows_of_outcomes`).  The count is by conditional state, two cells for each.  The
paper's count for codes agrees with it: the fullest physical string "has up to `2^N` conditional
states to hold", and "Where the equal and the opposite case both occur and the `2^N` conditional
states are superpositions that all differ in probability, as in a random state, that string
needs `2^N` blocks of at least two cells".  Two cells for each state meet the two hypotheses
(`Coding.two_cells_each_model`).  Sources: Postulate 1's "No ring has more than `L` cells"
(`hL`), and its sentence on the bits as the possible outcomes of one measurement, with its
sentence that any two qubits can be measured jointly (`hout`); the conditions: `1 ≤ N`,
`2^{N−1}` joint outcomes of the first `N − 1` logical qubits, and `hcond`, as above. -/
theorem coding_step {n : ℕ} (C₀ : AddSubgroup (Coding.Word n)) (v : Coding.Word n)
    {K W Cell : Type*} [Fintype K] [Fintype W] [Fintype Cell] (N L : ℕ) (hN : Condition.one_le N)
    (hK : Condition.card_outcomes K N) (p : K → ZMod 2 → ℝ) (κ : W → K) (g : W → ℝ)
    (P : Finset (Fin n)) (w : W) (u : Coding.Word n) (j : Fin n)
    (hL : P1.ring_cells Cell L) (e : Cell → W × Coding.Word n) (b : Cell → Bool)
    (pr : ℝ → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr
      (fun x => Coding.jointBitGiven C₀ v p κ g P (e x).1 (e x).2 j) b)
    (hcond : Condition.conditional_states pr
      (fun wu : W × Coding.Word n => Coding.jointBitGiven C₀ v p κ g P wu.1 wu.2 j)) :
    (Coding.jointBitGiven C₀ v p κ g P w u j = 0 ∨ Coding.jointBitGiven C₀ v p κ g P w u j = 1 ∨
      Coding.jointBitGiven C₀ v p κ g P w u j = 1 / 2 ∨
      Coding.jointBitGiven C₀ v p κ g P w u j = p (κ w) 1 / (p (κ w) 0 + p (κ w) 1) ∨
      Coding.jointBitGiven C₀ v p κ g P w u j = p (κ w) 0 / (p (κ w) 0 + p (κ w) 1)) ∧
    (Coding.condStates C₀ v p κ g P j).card ≤ 2 ^ N ∧
    2 * (Coding.condStates C₀ v p κ g P j).card ≤ L := by
  classical
  exact ⟨Coding.css_conditional_joint C₀ v p κ g P w u j,
    Coding.card_condStates_le C₀ v N hN hK p κ g P j,
    (Coding.two_mul_card_states_le _ e b (Coding.shows_of_outcomes e b pr hcond hout)).trans hL⟩

/-- **The repetition code** (Sec. IV.A): only the fixed and the equal case occur, so a physical
string has no more conditional states to hold than a logical string, `2^{N−1}`; and its string, on
a ring of at most `L` cells, has two cells for each.  The first two parts are coding theory, which
needs none of the premises; the third is the room of `coding_step` for this code.  The paper's
"the ceiling stays `204`" rests on the second part: two cells for each of at most `2^{N−1}` states
are no more than a logical string asks.  Sources: as `coding_step`, without the condition
`1 ≤ N`. -/
theorem repetition_code {n : ℕ} {K W Cell : Type*} [Fintype K] [Fintype W] [Fintype Cell]
    (N L : ℕ) (hK : Condition.card_outcomes K N) (q : ZMod 2 → ℝ) (p : K → ZMod 2 → ℝ)
    (κ : W → K) (g : W → ℝ) (P : Finset (Fin n)) (u : Coding.Word n) (j : Fin n)
    (hL : P1.ring_cells Cell L) (e : Cell → W × Coding.Word n) (b : Cell → Bool)
    (pr : ℝ → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr
      (fun x => Coding.jointBitGiven ⊥ (fun _ => 1) p κ g P (e x).1 (e x).2 j) b)
    (hcond : Condition.conditional_states pr
      (fun wu : W × Coding.Word n => Coding.jointBitGiven ⊥ (fun _ => 1) p κ g P wu.1 wu.2 j)) :
    (Coding.bitGiven ⊥ (fun _ => 1) q P u j = 0 ∨ Coding.bitGiven ⊥ (fun _ => 1) q P u j = 1 ∨
      Coding.bitGiven ⊥ (fun _ => 1) q P u j = q 1 / (q 0 + q 1)) ∧
    (Coding.condStates ⊥ (fun _ => 1) p κ g P j).card ≤ 2 ^ (N - 1) ∧
    2 * (Coding.condStates ⊥ (fun _ => 1) p κ g P j).card ≤ L := by
  classical
  exact ⟨Coding.repetition_conditional q P u j,
    Coding.card_condStates_repetition N hK p κ g P j,
    (Coding.two_mul_card_states_le _ e b (Coding.shows_of_outcomes e b pr hcond hout)).trans hL⟩

/-- **A logical qubit read as the parity of a line: the ceiling is `2^{N+1} ≤ L`** (Sec. IV.A).  In
every code whose logical bit is the parity of a line of physical bits, the last bit of the line,
given the parity of the rest, is the logical bit or its opposite
(`Coding.LineCode.lastGivenRest_eq`; this first part holds in every line code and needs none of
the hypotheses).  Where every reading of the rest of the line occurs in both logical states
(`hm`), the last bit, given the earlier blocks and the rest of the line, is the last logical bit
or its opposite, so both cases occur.  For `N` logical qubits in a random state it then has
exactly `2^N` conditional states strictly between `0` and `1`, twice a logical string's.  Its
string, on a ring of at most `L` cells, has two cells for each of them, as in `coding_step`, so
`2^{N+1} ≤ L` (`Coding.ceiling_line_code`).  The first three parts are coding theory, which takes
none of the premises; the fourth is the room.  Sources: Postulate 1's "No ring has more than `L`
cells" (`hL`), and its sentence on the bits as the possible outcomes of one measurement, with
its sentence that any two qubits can be measured jointly (`hout`); the conditions: every reading
of the rest of the line in both logical states (`hm`), `2^{N−1}` outcomes of the earlier logical
qubits, the random state, and `hcond`: each conditional state that is a superposition occurs
with either value of the bit. -/
theorem line_code {n : ℕ} {K W Cell : Type*} [Fintype K] [Fintype W] [Fintype Cell]
    (code : Coding.LineCode n) (q : ZMod 2 → ℝ) (s : ZMod 2) (hm : Condition.line_match code)
    (N L : ℕ) (hK : Condition.card_outcomes K N) (p : K → ZMod 2 → ℝ) (κ : W → K) (g : W → ℝ)
    (hrand : Condition.line_random N p κ g)
    (hL : P1.ring_cells Cell L) (e : Cell → W × Coding.Word n) (b : Cell → Bool)
    (pr : ℝ → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr (fun x =>
      Coding.jointBitGiven code.C₀ code.v p κ g (code.S.erase code.j) (e x).1 (e x).2 code.j) b)
    (hcond : Condition.conditional_states pr (fun wu : W × Coding.Word n =>
      Coding.jointBitGiven code.C₀ code.v p κ g (code.S.erase code.j) wu.1 wu.2 code.j)) :
    code.lastGivenRest q s = Coding.caseProb q s ∧
    (∀ (w : W) (u : Coding.Word n), g w ≠ 0 →
      Coding.jointBitGiven code.C₀ code.v p κ g (code.S.erase code.j) w u code.j =
        Coding.caseProb (p (κ w)) (code.rest u)) ∧
    (Coding.condStates code.C₀ code.v p κ g (code.S.erase code.j) code.j).card = 2 ^ N ∧
    2 ^ (N + 1) ≤ L := by
  classical
  exact ⟨code.lastGivenRest_eq q s, fun w u hg => code.jointBitGiven_rest hm p κ g w u hg,
    code.card_lineStates hm N hrand.1 hK p hrand.2.1 κ g hrand.2.2.1 hrand.2.2.2,
    (Coding.ceiling_line_code N (Fintype.card Cell) hrand.1 rfl hK code hm p hrand.2.1 κ g
      hrand.2.2.1 hrand.2.2.2 e b (Coding.shows_of_outcomes e b pr hcond hout)).trans hL⟩

/-- **In the surface code the ceiling is `2^{N+1} ≤ L`** (Sec. IV.A, the ceiling of `203` logical
qubits): the surface code of every distance `d ≥ 2` is a line code in which every reading of the
rest of the row occurs in both logical states (`Coding.surfaceCode_match`, the first part, which
is coding theory), so for `N` logical qubits in a random state the last bit of the row has exactly
`2^N` conditional states to hold, and its string, on a ring of at most `L` cells, needs
`2^{N+1} ≤ L`: the ceiling for logical qubits is one below the physical one
(`Coding.ceiling_line_code`).  The first two parts are coding theory, which takes none of the
premises; the third is the room, as in `coding_step`.  Two cells for each conditional state meet
its two hypotheses (`Coding.two_cells_each_model`), and the second part counts `2^N` of them.
Sources: Postulate 1's "No ring has more than `L` cells" (`hL`), and its sentence on the bits as
the possible outcomes of one measurement, with its sentence that any two qubits can be measured
jointly (`hout`); the conditions: `d ≥ 2`, `2^{N−1}` outcomes of the earlier logical qubits, the
random state, and `hcond`: each conditional state that is a superposition occurs with either
value of the bit. -/
theorem surface_code {K W Cell : Type*} [Fintype K] [Fintype W] [Fintype Cell] (d : ℕ)
    (hd : Condition.two_le d) (N L : ℕ) (hK : Condition.card_outcomes K N) (p : K → ZMod 2 → ℝ)
    (κ : W → K) (g : W → ℝ) (hrand : Condition.line_random N p κ g)
    (hL : P1.ring_cells Cell L) (e : Cell → W × Coding.Word (d * d)) (b : Cell → Bool)
    (pr : ℝ → Bool → ℝ)
    (hout : P1.outcomes_at_positions pr (fun x =>
      Coding.jointBitGiven (Coding.surfaceCode d hd).C₀ (Coding.surfaceCode d hd).v p κ g
        ((Coding.surfaceCode d hd).S.erase (Coding.surfaceCode d hd).j) (e x).1 (e x).2
        (Coding.surfaceCode d hd).j) b)
    (hcond : Condition.conditional_states pr (fun wu : W × Coding.Word (d * d) =>
      Coding.jointBitGiven (Coding.surfaceCode d hd).C₀ (Coding.surfaceCode d hd).v p κ g
        ((Coding.surfaceCode d hd).S.erase (Coding.surfaceCode d hd).j) wu.1 wu.2
        (Coding.surfaceCode d hd).j)) :
    (Coding.surfaceCode d hd).Match ∧
    (Coding.condStates (Coding.surfaceCode d hd).C₀ (Coding.surfaceCode d hd).v p κ g
      ((Coding.surfaceCode d hd).S.erase (Coding.surfaceCode d hd).j)
      (Coding.surfaceCode d hd).j).card = 2 ^ N ∧
    2 ^ (N + 1) ≤ L := by
  classical
  exact ⟨Coding.surfaceCode_match d hd,
    (Coding.surfaceCode d hd).card_lineStates (Coding.surfaceCode_match d hd) N hrand.1 hK p
      hrand.2.1 κ g hrand.2.2.1 hrand.2.2.2,
    (Coding.ceiling_line_code N (Fintype.card Cell) hrand.1 rfl hK (Coding.surfaceCode d hd)
      (Coding.surfaceCode_match d hd) p hrand.2.1 κ g hrand.2.2.1 hrand.2.2.2 e b
      (Coding.shows_of_outcomes e b pr hcond hout)).trans hL⟩

/-! ### Sec. IV.C: the horizon with a mass, the carriers, the law (with a black hole's horizon,
Sec. IV.D, and the scale at every epoch, Secs. V and VI) -/

/-- **The horizon with a mass inside holds `L_M²/4` bits** (Sec. IV.C): the mass draws the horizon
in by `GM/c²`, to `R_Λ − GM/c²` to first order, and the entropy density, the law `η` at any
crossing, one value by Postulate 2's two clauses and the count's at leading order, gives that area
`L_M²/4` bits with `L_M = L − 2α/ln 2`, the count `N_s` of that sphere.  Sources:
Postulate 2's two clauses on laws (one density); `G` (`Derived`); the constant of the solution
without a mass (`Derived`); the count's density at leading order (`Approx`); the conditions: the
two crossings are crossings, the horizon's radius.  It takes the register, the structure `Horizon`,
which carries Postulate 2's clauses on incidence. -/
theorem massive_horizon {H : Horizon L} (R : Reg) (G M Λ rh : ℝ)
    (η : H.Cell → H.Loop → ℝ) (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀)
    (hJ : Derived.jacobson_G R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh) (hcount : Approx.count_density H R η l₀ x₀ rh)
    (l : H.Loop) (x : H.Cell) (hx : Condition.on_ring H l x) :
    R.Ns (R.RL - G * M / R.c ^ 2) = (R.L - 2 * R.α M / R.ln2) ^ 2 / 4 ∧
    η x l * (4 * R.pi * (R.RL - G * M / R.c ^ 2) ^ 2)
      = R.kB * ((R.L - 2 * R.α M / R.ln2) ^ 2 / 4) * R.ln2 := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hc : η x₀ l₀ = R.kB * (R.Rhor * R.ln2) / (4 * R.pi * rh ^ 2) := hcount
  have hη : η x₀ l₀ = R.η := by rw [hc, hr]; rfl
  obtain ⟨hone, harea⟩ := Symmetry.massive_horizon_density R G M η hsym hdir h₀ hη hJ
  exact ⟨R.massive_horizon_count G M hJ, by rw [hone l x hx]; exact harea⟩

/-- **A black hole's horizon holds `L'²/4` bits at the register's one density** (Sec. IV.D): the
area `4πr_s²`, `r_s = 2GM/c²`, at the entropy density, the law `η` at any crossing, one value by
Postulate 2's two clauses and the count's at leading order, gives `(L'²/4) ln 2` with
`L' = 4πGM/c²ℓ_c` cells around it.  Sources: Postulate 2's two clauses on laws; the count's
density at leading order (`Approx`); the constant of the solution without a mass (`Derived`); the
conditions: the two crossings are crossings, the horizon's radius.  It takes the register, the
structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem black_hole_horizon {H : Horizon L} (R : Reg) (G M Λ rh : ℝ)
    (η : H.Cell → H.Loop → ℝ) (hsym : P2.homogeneous H η) (hdir : P2.directions H η)
    {l₀ : H.Loop} {x₀ : H.Cell} (h₀ : Condition.on_ring H l₀ x₀)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (hcount : Approx.count_density H R η l₀ x₀ rh)
    (l : H.Loop) (x : H.Cell) (hx : Condition.on_ring H l x) :
    η x l * (4 * R.pi * (2 * G * M / R.c ^ 2) ^ 2)
      = R.kB * ((4 * R.pi * G * M / (R.c ^ 2 * R.ℓc)) ^ 2 / 4) * R.ln2 := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hc : η x₀ l₀ = R.kB * (R.Rhor * R.ln2) / (4 * R.pi * rh ^ 2) := hcount
  have hη : η x₀ l₀ = R.η := by rw [hc, hr]; rfl
  obtain ⟨hone, harea⟩ := Symmetry.black_hole_density R G M η hsym hdir h₀ hη
  rw [hone l x hx]; exact harea

/-- **Why the temperature cannot lead** (Sec. IV.C): were gravity the excess of the Deser–Levin
temperature over the floor, the Unruh temperature of Newton's field `g_N` being `T′ − T_dS`
(`hled`, the rejected alternative's premise), then `√(a² + a_Λ²) − a_Λ = g_N`, so
`a² = g_N² + 2a_Λ g_N`, the deep form with `a_M = 2a_Λ = 2c²/r_h`, nine times the observed value
(`Numerics.temperature_led_numbers`).
Sources: the Deser–Levin temperature and the thermal horizons, the cosmological one and that of
`g_N` (thermodynamics); the constant `Λ = 3/R_Λ²` (`Derived`), which makes the surface gravity of
the horizon `a_Λ` (`Reg.surface_gravity_eq`); and the conditions: `g_N > 0`, `r_h` the radius of
the horizon, and the alternative's premise. -/
theorem temperature_led (R : Reg) (G Λ rh a gN T' TdS TN : ℝ) (hgN : Condition.pos gN)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (hDL : Thermo.deser_levin R G Λ rh a T')
    (I1dS : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) TdS)
    (I1N : Thermo.horizon_thermal R gN TN) (hled : Condition.temperature_led T' TdS TN) :
    a ^ 2 = gN ^ 2 + 2 * R.aΛ * gN ∧ 2 * R.aΛ = 2 * R.c ^ 2 / rh := by
  have hr := R.horizon_radius_eq G Λ rh hdS hrh.1 hrh.2
  have hsg := R.surface_gravity_eq G Λ rh hdS hrh.1 hrh.2
  reg_facts R
  have haΛ : 0 < R.aΛ := by unfold Reg.aΛ; have := R.RL_pos; positivity
  -- the three temperatures: Deser–Levin's, the floor, and Unruh's at `g_N`
  have h1 : R.kB * T' = R.ℏ / (2 * R.pi * R.c) * Real.sqrt (a ^ 2 + R.aΛ ^ 2) := by
    have h : R.kB * T' =
        R.ℏ / (2 * R.pi * R.c) * Real.sqrt (a ^ 2 + (-R.gSdS G 0 Λ rh) ^ 2) := hDL
    rwa [hsg] at h
  have h2 : R.kB * TdS = R.ℏ * R.aΛ / (2 * R.pi * R.c) := by
    have h : R.kB * TdS = R.ℏ / (R.La (-R.gSdS G 0 Λ rh) * R.tc) := I1dS
    rw [hsg] at h
    exact R.T_Unruh R.aΛ TdS haΛ h
  have h3 : R.kB * TN = R.ℏ * gN / (2 * R.pi * R.c) := R.T_Unruh gN TN hgN I1N
  have hled' : T' - TdS = TN := hled
  have hk : R.ℏ / (2 * R.pi * R.c) ≠ 0 := by positivity
  have h4 : R.ℏ / (2 * R.pi * R.c) * (Real.sqrt (a ^ 2 + R.aΛ ^ 2) - R.aΛ) =
      R.ℏ / (2 * R.pi * R.c) * gN := by
    have h : R.kB * T' - R.kB * TdS = R.kB * TN := by rw [← hled']; ring
    rw [h1, h2, h3] at h
    linear_combination h
  obtain ⟨e1, e2⟩ := R.temperature_led a gN (mul_left_cancel₀ hk h4)
  exact ⟨e1, by rw [e2, hr]⟩

/-- **The share of a body's energy among its carriers, Eq. (share)** (Sec. IV.C).  The body's
energy is held by the carriers (`hcar`, Postulate 1), the fraction `b` of the sphere's strings
(`hNcar`), at the mean share `κT_a` of equipartition (`hκ`), and Newton's mean share, Eq. (E), is
`κT_N` per string of the sphere (`hκN`); with `I1` for the Unruh temperatures of `g_N` and of
`a`, and Jacobson's `G`, `κ = 2k_B ln 2`, two Landauer energies per string on average, and
`a = g_N/b`.  The carriers' mean share is then `ε_c = E/b`, with `E = Mc²/N_s` the body's energy
per string of the sphere, the mean over the sphere's strings, and that is at least `E` where
`b ≤ 1` (Sec. IV.C: "those strings then hold the larger mean share `E/b` of Eq. (share)").  It is two Landauer energies at the sphere's temperature,
`ε_c = 2k_BT_a ln 2`, and no premise or condition of the statement compares `E` with the matter
`u` that a string holds on average: the strings that carry the body's information hold on
average two Landauer energies each at the sphere's temperature, whatever `f = E/u` is.
Sources: Postulate 1's first sentence for a body's energy; equipartition and the thermal horizons
(thermodynamics); `G` (`Derived`); and the conditions: `M, r, a > 0`, the carrier fraction. -/
theorem carriers_share (R : Reg) (G M r a TN Ta b Ncar εc κ : ℝ)
    (hM : Condition.pos M) (hr : Condition.pos r) (ha : Condition.pos a)
    (hJ : Derived.jacobson_G R G)
    (I1N : Thermo.horizon_thermal R (G * M / r ^ 2) TN) (I1a : Thermo.horizon_thermal R a Ta)
    (hcar : P1.energy_in_carriers R M Ncar εc) (hNcar : Condition.carrier_fraction R b Ncar r)
    (hκ : Thermo.equipartition κ εc Ta) (hκN : Thermo.equipartition κ (M * R.c ^ 2 / R.Ns r) TN) :
    Derived.share_acceleration a (G * M / r ^ 2) b ∧ κ = 2 * R.kB * R.ln2 ∧
    M * R.c ^ 2 = 2 * R.Ns r * (R.kB * TN * R.ln2) ∧
    εc = M * R.c ^ 2 / R.Ns r / b ∧ εc = 2 * R.kB * Ta * R.ln2 ∧
    (b ≤ 1 → M * R.c ^ 2 / R.Ns r ≤ εc) := by
  reg_facts R
  have hr' : 0 < r := hr
  have hM' : 0 < M := hM
  have hG := (R.G_eq G hJ).1
  have hG0 : 0 < G := by rw [hG]; positivity
  have hgN : 0 < G * M / r ^ 2 := by positivity
  have hN := R.newton_share G M r TN hr' hM' hJ I1N
  have hNs : 0 < R.Ns r := by rw [R.bulk_counts r]; unfold Reg.n; positivity
  have hTN : 0 < R.kB * TN := by rw [R.T_Unruh _ TN hgN I1N]; positivity
  have hTN' : TN ≠ 0 := by
    intro h
    rw [h, mul_zero] at hTN
    exact lt_irrefl 0 hTN
  have hκN' : M * R.c ^ 2 = R.Ns r * (κ * TN) := by
    have h : M * R.c ^ 2 / R.Ns r = κ * TN := hκN
    rw [← h]; field_simp
  have hκv : κ = 2 * R.kB * R.ln2 := by
    have e : R.Ns r * (κ * TN) = R.Ns r * (2 * R.kB * R.ln2 * TN) := by
      rw [← hκN', hN]
      ring
    exact mul_right_cancel₀ hTN' (mul_left_cancel₀ hNs.ne' e)
  have hK : M * R.c ^ 2 = 2 * (b * R.Ns r) * (R.kB * Ta * R.ln2) := by
    have h1 : M * R.c ^ 2 = Ncar * εc := hcar
    have h2 : Ncar = b * R.Ns r := hNcar
    have h3 : εc = κ * Ta := hκ
    rw [h1, h2, h3, hκv]
    ring
  have hbpos : 0 < b := by
    have ha' : 0 < a := ha
    have hTa : 0 < R.kB * Ta := by rw [R.T_Unruh a Ta ha' I1a]; positivity
    have hMc : 0 < M * R.c ^ 2 := by positivity
    rw [hK] at hMc
    have : 0 < b * R.Ns r := by
      by_contra hcon
      push Not at hcon
      have : 2 * (b * R.Ns r) * (R.kB * Ta * R.ln2) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · linarith
        · positivity
      linarith
    exact pos_of_mul_pos_left this hNs.le
  have hεc : εc = M * R.c ^ 2 / R.Ns r / b := by
    have h1 : M * R.c ^ 2 = Ncar * εc := hcar
    have h2 : Ncar = b * R.Ns r := hNcar
    rw [h1, h2]
    field_simp
  have hεT : εc = 2 * R.kB * Ta * R.ln2 := by
    have h3 : εc = κ * Ta := hκ
    rw [h3, hκv]
    ring
  have hlarger : b ≤ 1 → M * R.c ^ 2 / R.Ns r ≤ εc := by
    intro hb1
    have hE : 0 < M * R.c ^ 2 / R.Ns r := by positivity
    rw [hεc, le_div_iff₀ hbpos]
    nlinarith
  exact ⟨R.share_acceleration M (R.Ns r) b TN Ta (G * M / r ^ 2) a hNs hbpos hgN ha hN hK I1N I1a,
    hκv, hN, hεc, hεT, hlarger⟩

/-- **Eq. (share) gives the pull of the mass exactly where `b = 1`** (Sec. IV.C).  The acceleration
of Eq. (share) is `a = g_N/b` (`hab`, derived in `carriers_share`), the carriers are the fraction
`b` of the sphere's `N_s(r)` strings (`hNcar`, the definition of `b`), and `a > 0` (`ha0`).  Then
`a` is the pull of the mass, the field `GM/r²` that a mass `M` adds to the Schwarzschild–de Sitter
field in its weak-field reading, at every `Λ` (`Reg.gSdS`, `Reg.pull`, `Reg.pull_eq`), if and only
if `b = 1`, and so, by the definition of `b`, if and only if the carriers are all the strings of
the sphere, `N_car = N_s(r)`.  So where `b ≠ 1` the acceleration of Eq. (share) is not that pull,
and in the paper `0 < b ≤ 1`; Sec. IV.C: Eq. (newton) "holds in the solution of Einstein's
equations about the body, so where `b < 1` Eq. (share) departs from them".  The statement takes
neither the balance of Sec. III nor a solution as a hypothesis: `pull` is a definition on the
metric function `fSdS`, as in `newton`.  The balance leads to that field by `jacobson_step`
and `schwarzschild_deSitter`, whose proof passes through Einstein's equations as `einstein`
does, and `share_on_solution` states this result on that solution, for the field of the mass
read off its metric, at the mass and the constant that the metric has and at a radius where the
solution holds.  Sec. IV.C: "The balance of Sec. III counts one Landauer energy for every ring
that a horizon gains, which is the case `b = 1`."  `Reg.clausius` states the balance's count.
Sources: the acceleration of the share (`Derived`, `share_acceleration`); the definitions `gSdS`
and `pull`, which take no premise; and the conditions: `a > 0`, the carrier fraction. -/
theorem share_at_pull (R : Reg) (G M Λ r a b Ncar : ℝ) (ha0 : Condition.pos a)
    (hNcar : Condition.carrier_fraction R b Ncar r)
    (hab : Derived.share_acceleration a (G * M / r ^ 2) b) :
    (Condition.pull_of R G M Λ r a ↔ b = 1) ∧
    (Condition.pull_of R G M Λ r a ↔ Ncar = R.Ns r) := by
  reg_facts R
  have ha0' : (0 : ℝ) < a := ha0
  have hab' : a = G * M / r ^ 2 / b := hab
  have hNcar' : Ncar = b * R.Ns r := hNcar
  -- `r = 0` or `b = 0` would make the acceleration of Eq. (share) zero
  have hr : r ≠ 0 := by
    rintro rfl
    rw [hab'] at ha0'
    simp at ha0'
  have hb : b ≠ 0 := by
    rintro rfl
    rw [div_zero] at hab'
    exact ha0'.ne' hab'
  have hNs : 0 < R.Ns r := by rw [R.bulk_counts r]; unfold Reg.n; positivity
  have key : Condition.pull_of R G M Λ r a ↔ b = 1 := by
    constructor
    · intro ha
      have h : a = R.pull G M Λ r := ha
      rw [R.pull_eq G M Λ r hr] at h
      rw [← h] at hab'
      have h1 : a * b = a := (eq_div_iff hb).1 hab'
      exact mul_left_cancel₀ ha0'.ne' (by rw [h1, mul_one])
    · rintro rfl
      show a = R.pull G M Λ r
      rw [R.pull_eq G M Λ r hr, hab', div_one]
  refine ⟨key, key.trans ⟨fun h => by rw [hNcar', h, one_mul], fun h => ?_⟩⟩
  rw [hNcar'] at h
  exact mul_right_cancel₀ hNs.ne' (by rw [h, one_mul])

/-- **Newton's law and Eq. (newton) hold on the solution about the body** (Secs. III.C, IV.B and
IV.C).  About a body at rest the solution of Einstein's equations is Schwarzschild–de Sitter:
between the radii `r₁` and `r₂` its metric has `e^{2α} = e^{−2β} = f`, with the mass `M` and the
constant `Λ` that the metric has (`hsol`), and `r` lies between those radii (`hr`).
`schwarzschild_deSitter` concludes `hsol` for some `Λ` and some `M`, between an inner radius above
zero and an outer radius, with Jacobson's step among its sources, and `jacobson_step` derives that
step from the balance of Sec. III: the heat that crosses a local horizon, the register's entropy on
it, and the Raychaudhuri equation.  Neither result fixes the value of the entropy density, and
`schwarzschild_deSitter` holds for any `G > 0`; the balance's count enters this statement through
`hJ`, `G` at the count's density at leading order (`jacobson_G`).  The field of the mass is read
off the metric: the metric's field in the weak-field reading, `(c²/2)(e^{2α})′(r)`, less `Reg.gSdS`
at `M = 0`, the field of the solution without the mass at the same `Λ`.  The statement has four
parts.  That field is the pull `Reg.pull` at the mass and the constant of the metric: it meets the
condition `pull_of` that `newton` takes and of which `share_at_pull` speaks.  It is `GM/r²`,
Newton's law.  At the temperature `T` of the horizon of an observer held at an acceleration equal
to that field (`I1`), `Mc² = 2N_s(r) k_BT ln 2`, two Landauer energies for each of the `N_s(r)`
strings, the first equality of Eq. (newton).  And in cells the field `g` is
`g/a_c = (M/m_c)/(πn² ln 2)`, its last line, where the paper writes `a` for the field and `α` for
`M/m_c`.  Sec. IV.B: "Einstein's equations, Eq. (einstein), have Newton's law as their weak-field
limit, Eq. (newton)."  Sec. IV.C: Eq. (newton) "holds in the solution of Einstein's equations about
the body".  `newton` states the last three parts for the definition `Reg.pull`, at a mass, a
constant and a radius of its own, and takes no solution; this statement holds them for the field
read off the metric.  `hM` is the body: with `G, M > 0` the metric of `hsol` excludes `r = 0`,
since just above `0` the function `f` is negative, and the field is a pull at a positive
temperature; `newton` takes `r > 0` and `a > 0` as conditions.  The four parts hold without `hM` as
well: for `M < 0` with a negative field and a negative temperature, and for `M = 0` by Lean's
convention for division by zero; the condition gives the statement its meaning.  The statement
takes no condition that the radii are positive, and the parts hold as well on a range of negative
radii, where no sphere is meant.  `I1` is the thermal premise at the pull itself, as in `newton`;
the statement does not derive that an observer held on the sphere sees that temperature, which
Sec. III.C states for where the pull far exceeds the push and the horizon's surface gravity.
`N_s(r)` is `Reg.Ns`, the count of Eq. (N), that of the sphere without the mass; the paper reads
the shortfall of area that the mass makes as lowering the count, so that Eq. (newton) holds to
first order in `GM/c²r` (Sec. III.C; `entropy_removed_sphere`), and that reading is no part of the
statement.  The weak-field reading of the metric's field is taken as a definition, the expression
`(c²/2)(e^{2α})′` of the statement, the reading that defines `Reg.gSdS`; the statement does not
derive it from the motion of a body.  It uses the first half of `hsol`, `e^{2α} = f`.  For the same
solution between positive radii, `komar_mass` states that `Mc²` is the Komar energy that the mass
adds.  Sources: the solution about the body and `G` (`Derived`: `schwarzschild_deSitter`,
`jacobson_G`); the horizon thermal at the field of the mass (thermodynamics); and the conditions:
`r` between `r₁` and `r₂`, `M > 0`. -/
theorem newton_on_solution (R : Reg) (G M Λ : ℝ) (α β : ℝ → ℝ) (r₁ r₂ r T : ℝ)
    (hsol : Derived.schwarzschild_deSitter R G M Λ α β r₁ r₂)
    (hr : Condition.between r r₁ r₂) (hJ : Derived.jacobson_G R G) (hM : Condition.pos M)
    (I1 : Thermo.horizon_thermal R
      (R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r) T) :
    R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r = R.pull G M Λ r ∧
    R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r = G * M / r ^ 2 ∧
    M * R.c ^ 2 = 2 * R.Ns r * (R.kB * T * R.ln2) ∧
    (R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r) / R.ac =
      (M / R.mc) / (R.pi * R.n r ^ 2 * R.ln2) := by
  reg_facts R
  have hM0 : (0 : ℝ) < M := hM
  have hG : 0 < G := by rw [(R.G_eq G hJ).1]; positivity
  -- the metric of `hsol` excludes `r = 0`: just above `0` the function `f` is negative
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨h1, h2⟩ := hr
    have hk0 : 0 < G * M / (2 * R.c ^ 2) := by positivity
    have hl0 : 0 < 1 / (1 + |Λ|) := by positivity
    set x := min (min (r₂ / 2) (G * M / (2 * R.c ^ 2))) (1 / (1 + |Λ|)) with hxdef
    have hx0 : 0 < x := lt_min (lt_min (by linarith) hk0) hl0
    have hxr2 : x < r₂ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have hxk : x ≤ G * M / (2 * R.c ^ 2) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hxl : x ≤ 1 / (1 + |Λ|) := min_le_right _ _
    have hf : 0 < R.fSdS G M Λ x := by
      rw [← (hsol x ⟨by linarith, hxr2⟩).1]; exact Real.exp_pos _
    unfold Reg.fSdS at hf
    have hk' : x * (2 * R.c ^ 2) ≤ G * M := (le_div_iff₀ (by positivity)).1 hxk
    have h4 : 4 ≤ 2 * G * M / (R.c ^ 2 * x) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hl' : x * (1 + |Λ|) ≤ 1 := (le_div_iff₀ (by positivity)).1 hxl
    have habs : 0 ≤ |Λ| := abs_nonneg Λ
    have hx1 : x ≤ 1 := by nlinarith
    have hax : |Λ| * x ≤ 1 := by nlinarith
    have hneg : -|Λ| ≤ Λ := neg_abs_le Λ
    have hΛ : -1 ≤ Λ * x ^ 2 := by nlinarith [mul_nonneg habs hx0.le]
    nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hev : (fun x => Real.exp (2 * α x)) =ᶠ[nhds r] R.fSdS G M Λ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx using (hsol x hx).1
  have hread : R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r =
      R.pull G M Λ r := by
    rw [hev.deriv_eq]
    rfl
  have hpull : R.pull G M Λ r = G * M / r ^ 2 := R.pull_eq G M Λ r hr0
  have hg0 : 0 < G * M / r ^ 2 := by positivity
  rw [hread, hpull] at I1 ⊢
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [R.T_Unruh _ T hg0 I1, R.bulk_counts r, (R.G_eq G hJ).1]
    unfold Reg.n
    field_simp
  · rw [(R.G_eq G hJ).1]
    unfold Reg.ac Reg.mc Reg.n
    field_simp

/-- **On the solution about the body the acceleration of Eq. (share) is the field of the mass, and
the first equality of Eq. (newton) holds at its temperature, exactly where `b = 1`** (Sec. IV.C).
About a body at rest the solution of Einstein's equations is Schwarzschild–de Sitter with the mass
`M` and the constant `Λ` that its metric has (`hsol`), and `r` lies where it holds (`hr`).
`newton_on_solution` states Newton's law and Eq. (newton) for the field of the mass read off the
metric, `(c²/2)(e^{2α})′(r)` less `Reg.gSdS` at `M = 0`: that field is `GM/r²`.  The acceleration
of Eq. (share) is `a = g_N/b` with `g_N = GM/r²` (`hab`, derived in `carriers_share`), the carriers
are the fraction `b` of the sphere's `N_s(r)` strings (`hNcar`, the definition of `b`), and the
horizon of an observer held at `a` is thermal at the temperature `T_a` of its period (`I1a`).  The
statement has three parts.  The acceleration `a` is the field of the mass if and only if `b = 1`,
and so if and only if the carriers are all the strings of the sphere, `N_car = N_s(r)`.  And the
first equality of Eq. (newton) holds at the temperature of `a`, `Mc² = 2N_s(r) k_BT_a ln 2`, if and
only if `b = 1`.  Sec. IV.C: Eq. (newton) "holds in the solution of Einstein's equations about the
body, so where `b < 1` Eq. (share) departs from them"; "The balance of Sec. III counts one Landauer
energy for every ring that a horizon gains, which is the case `b = 1`."  `Reg.clausius` states the
balance's count, the Landauer energy `k_BT ln 2` for each ring that a horizon gains.  The balance
leads to `hsol` by `jacobson_step` and `schwarzschild_deSitter`, whose proof passes through
Einstein's equations as `einstein` does, and its count enters through `hJ`, `G` at the count's
density at leading order (`jacobson_G`): with that `G`, two Landauer energies for each of the
`N_s(r)` strings at the temperature `T_a` of `a` are the energy `Mc²` exactly where `b = 1`, the
third part.  The files state the case `b = 1` in this way, through what the balance leads to; no
declaration states a balance with a carrier fraction.  In `hab` the field `g_N` is `GM/r²` at the
mass that the metric has, which by `newton_on_solution` is the field of the mass read off the
metric: the statement takes Eq. (share) for the body of the solution.  `carriers_share` derives
Eq. (share) for the mass whose energy `Mc²` the carriers hold.  `share_at_pull` states the first
two parts for the definition `Reg.pull`, at a mass, a constant and a radius of its own, and takes
no solution.  This statement takes neither the condition `a > 0` of `share_at_pull` nor a positive
radius, and does not derive them.  The acceleration `a` is negative where `b < 0`, and zero at
`b = 0` by Lean's convention for division by zero, where Eq. (share) has no value; there `I1a`
holds only with `T_a = 0`, by the same convention, and the three equivalences hold with both sides
false.  The range of radii may be negative, where no sphere is meant.  It needs that the field of
the mass is not zero: with `G, M > 0` the metric of `hsol` excludes `r = 0`, and the field is
positive; where it is zero, `a = 0` for every `b`, and the first equivalence fails at every
`b ≠ 1`.  The third part takes of the solution only that `r ≠ 0`.  `N_s(r)` is the count without
the mass, as in `newton_on_solution`.  The weak-field reading of the metric's field is taken as a
definition, the expression `(c²/2)(e^{2α})′` of the statement, the reading that defines `Reg.gSdS`;
the statement does not derive it from the motion of a body.  Sources: the solution about the body,
`G`, and the acceleration of the share (`Derived`: `schwarzschild_deSitter`, `jacobson_G`,
`share_acceleration`); the horizon thermal at `a` (thermodynamics); and the conditions: `r` between
`r₁` and `r₂`, `M > 0`, the carrier fraction. -/
theorem share_on_solution (R : Reg) (G M Λ : ℝ) (α β : ℝ → ℝ) (r₁ r₂ r Ta a b Ncar : ℝ)
    (hsol : Derived.schwarzschild_deSitter R G M Λ α β r₁ r₂)
    (hr : Condition.between r r₁ r₂) (hJ : Derived.jacobson_G R G) (hM : Condition.pos M)
    (hNcar : Condition.carrier_fraction R b Ncar r)
    (hab : Derived.share_acceleration a (G * M / r ^ 2) b)
    (I1a : Thermo.horizon_thermal R a Ta) :
    (a = R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r ↔ b = 1) ∧
    (a = R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r ↔
      Ncar = R.Ns r) ∧
    (M * R.c ^ 2 = 2 * R.Ns r * (R.kB * Ta * R.ln2) ↔ b = 1) := by
  reg_facts R
  have hM0 : (0 : ℝ) < M := hM
  have hG : 0 < G := by rw [(R.G_eq G hJ).1]; positivity
  have hMc : M * R.c ^ 2 ≠ 0 := by positivity
  -- Newton's law on the solution, at the temperature of an observer held at the field
  obtain ⟨-, hg, hE0, -⟩ := newton_on_solution R G M Λ α β r₁ r₂ r
    (R.ℏ / (R.La (R.c ^ 2 / 2 * deriv (fun x => Real.exp (2 * α x)) r - R.gSdS G 0 Λ r) * R.tc)
      / R.kB) hsol hr hJ hM
    (by show R.kB * _ = _; rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ R.kB_pos.ne')
  -- the radius is not zero: a sphere of no radius holds no string, and `Mc² > 0`
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hMc
    rw [hE0]
    unfold Reg.Ns
    simp
  have hr2 : 0 < r ^ 2 := by positivity
  have hg0 : 0 < G * M / r ^ 2 := by positivity
  rw [hg]
  have hab' : a = G * M / r ^ 2 / b := hab
  have hNcar' : Ncar = b * R.Ns r := hNcar
  have hNs : 0 < R.Ns r := by rw [R.bulk_counts r]; unfold Reg.n; positivity
  have key : a = G * M / r ^ 2 ↔ b = 1 := by
    constructor
    · intro h
      have hb : b ≠ 0 := by
        rintro rfl
        rw [div_zero] at hab'
        rw [hab'] at h
        exact hg0.ne h
      rw [h] at hab'
      have h1 : G * M / r ^ 2 * b = G * M / r ^ 2 := (eq_div_iff hb).1 hab'
      exact mul_left_cancel₀ hg0.ne' (by rw [h1, mul_one])
    · rintro rfl
      rw [hab', div_one]
  -- at the temperature of `a`, two Landauer energies for every string are `Mc²/b`
  have hE : 2 * R.Ns r * (R.kB * Ta * R.ln2) = M * R.c ^ 2 / b := by
    have I1a' : R.kB * Ta = R.ℏ / (R.La a * R.tc) := I1a
    rw [I1a', R.bulk_counts r, hab']
    unfold Reg.La Reg.tc Reg.n
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      simp
    · rw [(R.G_eq G hJ).1]
      field_simp
  refine ⟨key, key.trans ⟨fun h => by rw [hNcar', h, one_mul], fun h => ?_⟩, ?_⟩
  · rw [hNcar'] at h
    exact mul_right_cancel₀ hNs.ne' (by rw [h, one_mul])
  · rw [hE]
    constructor
    · intro h
      have hb : b ≠ 0 := by
        rintro rfl
        rw [div_zero] at h
        exact hMc h
      have h1 : M * R.c ^ 2 * b = M * R.c ^ 2 := (eq_div_iff hb).1 h
      exact mul_left_cancel₀ hMc (by rw [h1, mul_one])
    · rintro rfl
      rw [div_one]

/-- **The amplitude of a body's share at a string, from the count of bits** (Sec. IV.C).  The
string is on a ring whose cells are the type `Cell`, `n` in number.  `held S` is the mass energy
that a measurement on the manifold finds in the cells of `S`: it adds over cells (`hmass`), and
the bit of each cell holds the same (`hcells`).  So a set of cells holds the number of its cells
times what one cell's bit holds (`Law.mass_counts_bits`).  The strings of the sphere hold the
body's energy, `E = 2k_BT_N ln 2` per string on average (Eq. (E)), which is positive for
`T_N > 0`, and matter of their own, `u_o = u − Mc²/R` per string on average: the matter
`u = (1 − ln 2)ε_s` that a string holds on average less the body's part of that mean, which is
taken over the register's `R = L²/4 − L/2 + 1` largest rings, the exact count
(`Reg.ownMatter`).  The count is made once, for the sphere, with these two means on all the bits
of one string (`hstring`), so a set of `m` of its `n` cells holds `(m/n)(E + u_o)`
(`Law.mass_of_cells`).  The result is stated for the two means; it does not say that each string
holds them, nor that a string that carries the body's information does.  The share fills a set
of the string's cells and not one more, the string's own matter is in the bits of the other
cells, and `h` is the amplitude of the share's bits against that of the others (`hbits`).  All
the cells hold more than the share, since `u_o > 0`, so the share fills `m < n` cells, with
`m(E + u_o) ≤ nE < (m + 1)(E + u_o)`.  Each cell's bit is one possible outcome among the ring's
(`halike`), so the probability that the outcome is one of the share's bits is `m/n`, that of the
other bits is `(n − m)/n`, and `h` is the square root of their ratio: `h` is not negative, and
`h² = m/(n − m)` (`Law.share_amplitude`).  No share fills more than the string's bits, so the
result holds at every share, and it takes no condition on the share.  The premises can hold at
once at every share: every share `E ≥ 0` fills such a set of cells (`Law.fills_exists`,
`Law.share_bits_model`).  `share_leading_order` bounds the step from this amplitude to
`h = √(E/u)` (`Approx.share_amplitude`), which is at leading order in `1/L` and neglects the
body's part of `u`, and `law_whole_bits` bounds what the step changes in the law.
`fill_fraction`, `galactic_law`, `law_bounds` and `scale_mean` take the step.
Up to v18-69 the files took `h = √(E/u)` as one premise, `P1.share_amplitude`.  Up to v18-72
the count set `u` alone on the string's bits, so it ended at `E = u`, and for a larger share the
result took `h = √(E/u)` as a condition (`Condition.same_scale`).  Sec. IV.C:
"Mass is measured on the manifold, at places, and a place is a cell (Sec. II)."  "The measurement finds the bits in those cells and nothing else (Postulate 1), so mass energy is
counted in bits: cells without such bits show no mass."  "No cell differs from another (Postulate 2), so every bit counts the same."  "The strings of the sphere hold the body's energy, `E` per string on average."  "Apart from the body's energy they are like all other strings, so they also hold matter of their own: `u` per string on average, less the body's part of that average."  "We make the count once, for the sphere, with these two means on the `L` bits of one string."  "The body's share fills the fraction `E/(E+u)` of them, to within one bit, and the string's own matter fills the rest, the fraction `u/(E+u)`."  "A fraction of a string's bits is a probability, Eq. (raqm), and its square root is an amplitude, Eq. (qubit)."  "Against the amplitude of the string's own matter, the body's share therefore has the amplitude" `h`, Eq. (h).  "Neither fraction exceeds one, so the count holds at every `f`."
Data availability: "For Sec. IV.C the files count mass energy in bits, each step of the count a
named hypothesis, and derive from it the amplitude of a body's share, against that of the
string's own matter, at every share."
Sources: mass
energy found in the bits of its cells, the body's mean share and the string's own matter on all the bits of the one string on which the count is made, the share filling
whole bits of the string with `h` their amplitude against that of the string's other bits, and the bits as the possible outcomes,
alike, on the ring of one string (Postulate 1); no cell differing from another, for the mass
energy in a cell (Postulate 2); and the conditions: `u_o > 0`, which says that the body is less than
all the matter of the strings, and `T_N > 0`.  The set of cells is not empty: on an empty set
the count gives no mass energy, while `hstring` gives it the positive `E + u_o`, so the proof
builds that instance from `hmass`, `hstring`, `hu` and `hTN`. -/
theorem share_amplitude {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (R : Reg) (held : Finset Cell → ℝ) (read : Cell → ℝ) (h M TN εs : ℝ)
    (hu : Condition.pos (R.ownMatter εs M)) (hTN : Condition.pos TN)
    (hmass : P1.mass_in_bits held) (hcells : P2.cells_hold_alike held)
    (hstring : P1.string_matter_in_bits R held M TN εs) (halike : P1.ring_bits_alike read)
    (hbits : P1.share_bits R held read h TN) :
    Derived.share_amplitude_exact R (Fintype.card Cell) h M TN εs := by
  reg_facts R
  have hTN' : 0 < TN := hTN
  have hln2 := R.ln2_pos
  have hE : 0 ≤ 2 * R.kB * TN * R.ln2 := by positivity
  have : Nonempty Cell := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : held ∅ = 0 := by
      have := hmass ∅ ∅ (Finset.disjoint_empty_left _)
      simp at this
      linarith
    have hu' : (Finset.univ : Finset Cell) = ∅ := Finset.univ_eq_empty
    unfold P1.string_matter_in_bits at hstring
    rw [hu', h0] at hstring
    have : 0 < 2 * R.kB * TN * R.ln2 := by positivity
    have : (0 : ℝ) < R.ownMatter εs M := hu
    linarith
  exact Law.share_amplitude held read (2 * R.kB * TN * R.ln2) (R.ownMatter εs M) h hu hE hmass
    hcells hstring halike hbits

/-- **The amplitude of a body's share at leading order** (Sec. IV.C, Eq. (h)): the exact
amplitude `h` of `share_amplitude` (`hh`), on a string of `n` bits, against `√(E/u)`, the
amplitude that the step `Approx.share_amplitude` takes.  Write `u_o = u − Mc²/R` for the
string's own matter, with `R = L²/4 − L/2 + 1` the register's number of largest rings
(`Reg.ownMatter`), and `f_o = E/u_o`.  The step does two things, and the
result bounds each.  The first seven parts: what the whole bits change, at leading order in
`1/n`.  `h²` is at most `f_o` and less than `(1 + f_o)²/n` below it.  `√f_o` is at least `h` and
exceeds it by at most `(1 + f_o)/√n`.  Where the share is positive, `√f_o` exceeds `h` by at
most `(1 + f_o)²/(n√f_o)`.  Where the share is a whole number of bits, `k(E + u_o) = nE`, the
two are equal.  A share below one bit, `nE < E + u_o`, fills no bit, and `h = 0`
(`Law.share_leading_order`).  The last three parts: what the neglect of the body's part of `u`
changes, for a body of mass `M > 0`.  The amplitude that the step takes is
`√(E/u) = √(u_o/u) √f_o`, and it is at most `√f_o`.  The factor is `u_o/u = 1 − Mc²/(Ru)`,
one less the body's fraction of all the matter inside the horizon, which is `4.0×10⁻¹²` for
`10¹¹M_⊙` (`Numerics.body_fraction`, which counts the strings as `L²/4`, a relative change of
order `2/L` in that number).  On a largest ring `n = L` (`Horizon.card_ring`), so at
every fraction `f_o > 0`, `h = √(E/u)` is the exact amplitude to leading order in `1/L` and in
the body's fraction of the matter.  So much the step `Approx.share_amplitude` changes `h`, as
`carriers_leading_order` bounds what the step `Approx.carriers_leading` changes in `b`.  The
bounds are those of the amplitude alone, and `law_whole_bits` bounds what the step changes in
the law.
Sec. IV.C: the body's share fills the fraction `E/(E+u)` of the string's bits "to within one
bit".  "That part is the body's fraction of all the matter inside the horizon, `4×10⁻¹²` for `10¹¹M_⊙`, and we neglect it."  Data availability: "The three steps at leading order, the count's density, the share's amplitude,
and the carriers' fraction, are named as such, with their errors bounded in the files."
Sources: the exact amplitude of the body's share (`Derived`, `share_amplitude`); and the
condition `M > 0`. -/
theorem share_leading_order (R : Reg) (n : ℕ) (h M TN εs : ℝ) (hM : Condition.pos M)
    (hh : Derived.share_amplitude_exact R n h M TN εs) :
    h ^ 2 ≤ 2 * R.kB * TN * R.ln2 / R.ownMatter εs M ∧
    2 * R.kB * TN * R.ln2 / R.ownMatter εs M
        - (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / n < h ^ 2 ∧
    0 ≤ Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) - h ∧
    Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) - h
      ≤ (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) / Real.sqrt n ∧
    (0 < 2 * R.kB * TN * R.ln2 →
      Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) - h
        ≤ (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 /
          (n * Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M))) ∧
    ((∃ k : ℕ, k * (2 * R.kB * TN * R.ln2 + R.ownMatter εs M) = n * (2 * R.kB * TN * R.ln2)) →
      h = Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M)) ∧
    (n * (2 * R.kB * TN * R.ln2) < 2 * R.kB * TN * R.ln2 + R.ownMatter εs M → h = 0) ∧
    Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs)
      = Real.sqrt (R.ownMatter εs M / R.matter εs)
        * Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ∧
    Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs)
      ≤ Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ∧
    R.ownMatter εs M / R.matter εs
      = 1 - M * R.c ^ 2 / ((R.L ^ 2 / 4 - R.L / 2 + 1) * R.matter εs) := by
  reg_facts R
  have hM' : 0 < M := hM
  obtain ⟨huo, hE, p1, p2, p3, p4, p5, p6, p7⟩ :=
    Law.share_leading_order n (2 * R.kB * TN * R.ln2) (R.ownMatter εs M) h hh
  -- the strings' mean matter is the own matter and the body's part, over the register's rings
  have hR : 0 < R.L ^ 2 / 4 - R.L / 2 + 1 := by nlinarith [sq_nonneg (R.L - 1)]
  have hpart : 0 < M * R.c ^ 2 / (R.L ^ 2 / 4 - R.L / 2 + 1) := by positivity
  have hown : R.ownMatter εs M = R.matter εs - M * R.c ^ 2 / (R.L ^ 2 / 4 - R.L / 2 + 1) := rfl
  have hu : 0 < R.matter εs := by linarith
  have hle : R.ownMatter εs M ≤ R.matter εs := by linarith
  refine ⟨p1, p2, p3, p4, p5, p6, p7, ?_, ?_, ?_⟩
  · have hprod : 2 * R.kB * TN * R.ln2 / R.matter εs
        = R.ownMatter εs M / R.matter εs * (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) := by
      field_simp
    rw [hprod, Real.sqrt_mul (div_nonneg huo.le hu.le)]
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hE huo hle)
  · rw [hown]
    field_simp

/-- **What reaches a string, Eqs. (E), (u) and (f)** (Sec. IV.C): the body's energy per string of the
sphere, two Landauer energies at the Unruh temperature of `g_N` (`I1N`), in units of the mean
string's matter `u = (1 − ln 2)ε_s` (`Reg.matter`: "The body is a mass, and a mass is matter, not
heat, so we count the body's energy per string of the sphere in units of the matter a string
holds on average"), with the strings' mean energy `ε_s = k_BT_dS`, the mean of the
Gibbs distribution at the horizon's temperature (`hGibbs`; `Carriers.string_energy`), is
`f = g_N/a₀` with `a₀ = (1 − ln 2)c²/(2 ln 2 R_Λ)`, Eq. (f).  The second part is the definition of
`a₀` and takes no premise.  The third part: the body's energy per string exceeds the matter a
string holds on average exactly where `g_N > a₀` ("Nearer the body `f > 1`, and farther out
`f < 1`").  The fourth and fifth parts: the amplitude of the body's share against that of the
string's own matter, `h = √(E/u)`, is `h = √(g_N/a₀)`, and it is positive.  It is the
amplitude to leading order in `1/L` and with the body's part of `u` neglected, at every share
(`hh`, `Approx.share_amplitude`;
`share_amplitude` derives the exact amplitude and `share_leading_order` bounds the step).
Sources: the
strings' energies spread at the horizon's temperature,
and the thermal horizons (thermodynamics); the constant `Λ = 3/R_Λ²` (`Derived`); the amplitude
of the body's share, against that of the string's own matter, to leading order in `1/L` and
with the body's part of the strings' mean matter neglected
(`Approx`, `hh`); and the conditions: `g_N > 0` and `r_h` the
radius of the horizon. -/
theorem fill_fraction (R : Reg) (G Λ rh gN TN TdS εs h : ℝ) (above : ℝ → ℝ)
    (hgN : Condition.pos gN)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (I1N : Thermo.horizon_thermal R gN TN) (I1dS : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) TdS)
    (hGibbs : Thermo.energies_thermal R TdS εs above) (hh : Approx.share_amplitude R h TN εs) :
    Derived.fill_fraction R gN TN εs ∧
    R.a0 = (1 - R.ln2) * R.c ^ 2 / (2 * R.ln2 * R.RL) ∧
    (R.a0 < gN ↔ R.matter εs < 2 * R.kB * TN * R.ln2) ∧
    h = Real.sqrt (gN / R.a0) ∧ 0 < h := by
  have I1' := R.thermal_lap G Λ rh TdS hdS hrh.1 hrh.2 I1dS
  have hεs := R.string_energy εs TdS hGibbs.1 I1'
  have hff : 2 * R.kB * TN * R.ln2 / R.matter εs = gN / R.a0 :=
    R.fill_fraction gN TN TdS εs hgN I1N I1' hεs
  have hu : 0 < R.matter εs := by
    reg_facts R
    have hm : 0 < 1 - R.ln2 := by linarith [R.ln2_lt_one]
    have hT := (R.T_dS TdS I1').2
    have hTpos : 0 < R.kB * TdS := by rw [hT]; have := R.RL_pos; positivity
    unfold Reg.matter
    rw [hεs]
    exact mul_pos hm hTpos
  -- the amplitude of the share, `√(E/u)`, is `√(g_N/a₀)`
  have hh' : h = Real.sqrt (gN / R.a0) := by
    have h1 : h = Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs) := hh
    rw [h1, hff]
  refine ⟨hff, rfl, ?_, hh', ?_⟩
  · rw [← one_lt_div R.a0_pos, ← hff, one_lt_div hu]
  · rw [hh']
    exact Real.sqrt_pos.2 (div_pos hgN R.a0_pos)

/-- **The strings that carry a body's information: the rule, derived** (Sec. IV.C).  The body's
share has the amplitude `h` against that of the string's own matter, with `0 < h < L`.  It reaches the
string in equal parts, one per tick for each of the string's bits, and the parts add as
amplitudes (`hparts`).  A largest ring has `L` cells (`Horizon.card_ring`), so each tick adds the
amplitude `ε = h/L`: the second part.  In a free tick a string's global phase changes by the
body's change `Δb` and by the turn `E_st_c/ℏ` of the rest of its energy, one way or the
other, for every `E_s` (`hwith`), so the string parts from the body by `E_st_c/ℏ` per tick one
way or the other (`slip_against_body`).  The string carries the body's information when the
tick keeps its phase against the body's (`hcarry`, `Law.keepsAgainstBody`), and that holds
exactly when the tick with the slip keeps a phase, `Law.keepsPhase (E_st_c/ℏ) ε`
(`Law.keepsAgainstBody_either`), whatever that slip is and whichever way it turns.  For every
slip the phase holds exactly when the slip lies within `arcsin(h/L)` of a whole number of turns
(`Law.steady_phase_all_turns`, `Reg.phase_all_turns`): the third part.  So the carriers are the strings of energy at most
`E_thr = (ℏ/t_c) arcsin(h/L)`, the first range, and the strings of energy within `E_thr` of
`2πkℏ/t_c` for a whole number `k ≥ 1`.  The first range's threshold `E_thr` lies between
`h k_BT_dS` and `h k_BT_dS/√(1 − (h/L)²)` (`Reg.threshold_bounds`): the fourth and fifth parts.
The energies `E_s` are spread at the horizon's temperature (`hGibbs`), whose thermal energy
is `ℏ/(Lt_c)` (`I1dS`, `Reg.thermal_lap`).  Sec. IV.C: "Apart from the body's energy, the strings
of the sphere are like all other strings, so the energies `E_s` are spread over them at the horizon's temperature (Sec. IV.E), by the principle of maximum entropy, the
fraction `e^{−x}` of them above `x k_BT_dS`."  "So the fraction `e^{−h}` of the strings have
`E_s > h k_BT_dS`, and those strings miss the body."  The fraction `b` is the one that every
distribution of the energies with that spread gives to the carriers (`hcarry`).  Such a distribution exists
(`Law.gibbs_measure_exists`), and it gives the carriers the fraction
`b = (1 − e^{−L arcsin(h/L)})(1 + (e^{L arcsin(h/L)} + 1)/(e^{2πL} − 1))`
(`Reg.carriers_rule_iff`): the first part.  The premises hold for every change `Δb` of the
body's phase in the tick, of any size and either way, for every phase `θ` of the body, and
whichever way each string's own turn goes, and so does the result: the fraction depends on none
of them.  That fraction is at least `1 − e^{−h}`, Eq. (b), and
at most `(1 − e^{−h/√(1 − (h/L)²)})(1 + 4e^{−3πL/2})` (`Law.fraction_bounds`): the sixth and
seventh parts.  The eighth and ninth parts: `b` exceeds the first range's fraction
`1 − e^{−L arcsin(h/L)}` by the fraction of the strings whose turn lies near one or more whole
turns (`Law.range_fractions`), which is positive and below `e^{−3πL/2}`
(`Law.whole_turns_bounds`).  Sec. IV.C: "The exceptions are the strings whose slip per tick lies
within `arcsin(h/L)` of one or more whole turns."  "A whole turn is no turn, so they carry the
body's information too; they are a fraction below `e^{−3πL/2}` of the strings."  The seventh
part uses `L ≥ 1`, which the count's `4 ≤ L` gives (`Horizon.four_le`).  Up to v18-68 the files
took the carriers as a premise, the strings whose threshold the amplitude of the share exceeds
(`P1.carriers_by_amplitude`), with the threshold's distribution as a premise
(`Thermo.max_entropy_threshold`); `carriers_leading_order` bounds the step from the derived rule
to Eq. (b).  Sources: the change of a string's phase with the body's, the share's parts per
tick and the rule of the phase (Postulate 1, with Sec. II's definition of energy); the strings' energies spread at the horizon's temperature, and
the horizon thermal at the temperature of its period (thermodynamics); the constant
`Λ = 3/R_Λ²` (`Derived`); Sec. II's largest ring of `L` cells and Postulate 2's fourth clause,
which gives `4 ≤ L` (the structure `Horizon`); and the conditions: `R.L = L`, `0 < h < L`, `r_h`
the radius of the horizon.  Data availability: "From these the files derive the rule by which a
string carries that information, and they prove that the ticks draw the string's phase to a phase
that holds."  The rule is this result, from the three statements that Data availability names
(`P1.phase_with_body`, `P1.share_in_parts`, `P1.carriers_hold_phase`) and the thermodynamic
premises above; the ticks' draw is `phase_against_body`, with `phase_under_tick`. -/
theorem carriers_exact (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (G Λ rh TdS εs h ε b : ℝ) (above : ℝ → ℝ) (hrange : Condition.share_below_L R h)
    (hdS : Derived.deSitter_horizon R G Λ) (hrh : Condition.horizon_radius R G Λ rh)
    (I1dS : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) TdS)
    (hGibbs : Thermo.energies_thermal R TdS εs above)
    (turn : ℝ → ℝ) (Δb θ : ℝ) (hwith : P1.phase_with_body R turn Δb)
    (hparts : P1.share_in_parts H h ε) (hcarry : P1.carriers_hold_phase b ε above turn Δb θ) :
    Derived.carriers_exact R b h ∧ ε = h / R.L ∧
    (∀ Es : ℝ, 0 ≤ Es → (Law.keepsAgainstBody (turn Es) Δb ε θ ↔
      ∃ k : ℕ, |Es * R.tc / R.ℏ - 2 * Real.pi * k| ≤ Real.arcsin (h / R.L))) ∧
    h * (R.kB * TdS) ≤ R.ℏ / R.tc * Real.arcsin (h / R.L) ∧
    R.ℏ / R.tc * Real.arcsin (h / R.L) ≤ h * (R.kB * TdS) / Real.sqrt (1 - (h / R.L) ^ 2) ∧
    1 - Real.exp (-h) ≤ b ∧
    b ≤ (1 - Real.exp (-(h / Real.sqrt (1 - (h / R.L) ^ 2)))) *
      (1 + 4 * Real.exp (-(3 * Real.pi / 2 * R.L))) ∧
    0 < b - (1 - Real.exp (-(R.L * Real.arcsin (h / R.L)))) ∧
    b - (1 - Real.exp (-(R.L * Real.arcsin (h / R.L)))) < Real.exp (-(3 * Real.pi / 2 * R.L)) := by
  obtain ⟨hh0, hhL⟩ := hrange
  have hLpos := R.L_pos
  -- the count's `4 ≤ L`
  have hL1 : (1 : ℝ) ≤ R.L := by
    have hL' : 4 ≤ L := H.four_le
    have hRL' : R.L = L := hRL
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'
    rw [hRL']
    linarith
  have I1' := R.thermal_lap G Λ rh TdS hdS hrh.1 hrh.2 I1dS
  -- a largest ring has `L` cells, so each tick adds the amplitude `h/L`
  have hε : ε = h / R.L := by
    obtain ⟨l⟩ := H.exists_ring
    have h1 : ((Fintype.card {x // x ∈ H.cells l} : ℕ) : ℝ) * ε = h := hparts l
    have hc : Fintype.card {x // x ∈ H.cells l} = L := H.card_ring l
    have hRL' : R.L = L := hRL
    rw [hc, ← hRL'] at h1
    rw [← h1]
    field_simp
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hh0 hLpos
  have hε1 : ε < 1 := by rw [hε, div_lt_one hLpos]; exact hhL
  -- the string's change is the body's change and its slip one way or the other, so the
  -- condition against the body is the condition of the slip alone
  have hkeep : ∀ Es : ℝ, Law.keepsAgainstBody (turn Es) Δb ε θ ↔
      Law.keepsPhase (Es * R.tc / R.ℏ) ε :=
    fun Es => Law.keepsAgainstBody_either (turn Es) (Es * R.tc / R.ℏ) Δb ε θ (hwith Es)
  have hset : {Es : ℝ | 0 ≤ Es ∧ Law.keepsAgainstBody (turn Es) Δb ε θ} =
      {E : ℝ | 0 ≤ E ∧ Law.keepsPhase (E * R.tc / R.ℏ) ε} := by
    ext Es
    simp only [Set.mem_ofPred_eq, hkeep Es]
  have hcarry' : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ],
      (∀ x : ℝ, 0 ≤ x → (μ (Set.Ioi x)).toReal = above x) →
      b = (μ {E : ℝ | 0 ≤ E ∧ Law.keepsPhase (E * R.tc / R.ℏ) ε}).toReal := by
    intro μ _ hμ
    rw [← hset]
    exact hcarry μ hμ
  -- the rule of the phase over every turn, with the spread of the strings' energies
  have hb : b = (1 - Real.exp (-(R.L * Real.arcsin (h / R.L)))) *
      (1 + (Real.exp (R.L * Real.arcsin (h / R.L)) + 1) /
        (Real.exp (2 * Real.pi * R.L) - 1)) := by
    have h1 := (R.carriers_rule_iff TdS b ε above hε0 hε1 I1' hGibbs.2).1 hcarry'
    rwa [hε] at h1
  -- the carriers at every turn
  have hturns : ∀ Es : ℝ, 0 ≤ Es → (Law.keepsAgainstBody (turn Es) Δb ε θ ↔
      ∃ k : ℕ, |Es * R.tc / R.ℏ - 2 * Real.pi * k| ≤ Real.arcsin (h / R.L)) := by
    intro Es hEs
    rw [hkeep Es, ← hε]
    exact (R.phase_all_turns ε Es hε0 hε1 hEs).1
  obtain ⟨ht1, ht2⟩ := R.threshold_bounds TdS h I1' hh0.le hhL
  obtain ⟨hb1, hb2⟩ := Law.fraction_bounds R.L h b hL1 hh0.le hhL hb
  obtain ⟨-, hw1, hw2⟩ := Law.whole_turns_bounds R.L h b hLpos hh0 hb
  exact ⟨hb, hε, hturns, ht1, ht2, hb1, hb2, hw1, hw2⟩

/-- **The tick's action on the phase of a string of the register** (Sec. IV.C).  The turn per
tick is `Δ = Et_c/ℏ`, Sec. II's definition of energy at the energy `E`, and the tick adds to the
string the amplitude `ε` of the body's share.  The statement holds for every real `E`.  With
`E = E_s` or `E = −E_s`, `Δ` is the slip of the string against the body per tick one way
or the other (`slip_against_body`), so the two parts below hold both ways.  The statement gives the
two parts for a tick with a given turn `Et_c/ℏ`;
`phase_against_body` states them for the string's phase against the body, from
`P1.phase_with_body`.  The first part: `ε = h/L`, since the share's parts add up to its amplitude `h`
(`hparts`) and a largest ring has `L` cells (`Horizon.card_ring`), as in `carriers_exact`.  The
second part: where the added amplitude is smaller than the size of the sine of the turn, `ε < |sin Δ|`, the tick keeps no
phase (`Law.keepsPhaseAt`), and for every phase `φ` the phase after the tick (`Law.tickPhase`)
differs from `φ` by an angle whose sine has the sign of `sin Δ`, so the phase moves the same
way at every tick (`Law.phase_slips`, `Law.tickPhase_spec`).  The third part, inside the
range: where `|sin Δ| < ε` and `cos Δ > 0`, the tick keeps the phase `φ₀ = arcsin(sin Δ/ε)`
(`Law.kept_phases`), and from every phase strictly between `−π − φ₀` and `π − φ₀` the repeated
tick converges to `φ₀` (`Law.tick_converges`); `Reg.phase_under_tick` states both parts for
`ε = h/L`.  Neither part treats the edge of the range, `|sin Δ| = ε` with `cos Δ > 0`, where the tick keeps a phase (`Law.steady_phase_all_turns`, `Law.keepsPhase_iff_kept`) and no
convergence is stated, or the turns within `arcsin ε` of an odd number of half turns, where `|sin Δ|
≤ ε` and `cos Δ < 0`.  At the turns within `arcsin ε` of an odd number of half turns, which are
outside the range, the tick keeps no phase (`Law.keepsPhase_iff_kept`), and no statement gives the
way in which the phase moves.  Of the first sentence quoted below, the files prove that the tick
keeps no phase at any turn outside the range, and that the phase moves the same way at every tick
where `ε < |sin Δ|`.  Sec. IV.C: "Where the slip per tick is larger, the global phase slips at every
tick and the string takes no phase from the body."  "Where it is smaller, the ticks draw the
global phase to a phase that they leave unchanged, as the Lean files also prove."  Data
availability: "From these the files derive the rule by which a string carries that
information, and they prove that the ticks draw the string's phase to a phase that holds."
Sources: the share's parts per tick (Postulate 1); Sec. II's largest ring of `L` cells (the
structure `Horizon`); and the conditions: `R.L = L` and `0 < h < L`. -/
theorem phase_under_tick (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (h ε E : ℝ) (hrange : Condition.share_below_L R h) (hparts : P1.share_in_parts H h ε) :
    ε = h / R.L ∧
    (ε < |Real.sin (E * R.tc / R.ℏ)| →
      ∀ φ : ℝ, ¬ Law.keepsPhaseAt (E * R.tc / R.ℏ) ε φ ∧
        0 < Real.sin (E * R.tc / R.ℏ) * Real.sin (Law.tickPhase (E * R.tc / R.ℏ) ε φ - φ)) ∧
    (|Real.sin (E * R.tc / R.ℏ)| < ε → 0 < Real.cos (E * R.tc / R.ℏ) →
      ∃ φ₀ : ℝ, Law.keepsPhaseAt (E * R.tc / R.ℏ) ε φ₀ ∧
        ∀ φ : ℝ, -Real.pi - φ₀ < φ → φ < Real.pi - φ₀ →
          Tendsto (fun k => (Law.tickPhase (E * R.tc / R.ℏ) ε)^[k] φ) atTop (𝓝 φ₀)) := by
  obtain ⟨hh0, hhL⟩ := hrange
  have hLpos := R.L_pos
  -- a largest ring has `L` cells, so each tick adds the amplitude `h/L`
  have hε : ε = h / R.L := by
    obtain ⟨l⟩ := H.exists_ring
    have h1 : ((Fintype.card {x // x ∈ H.cells l} : ℕ) : ℝ) * ε = h := hparts l
    have hc : Fintype.card {x // x ∈ H.cells l} = L := H.card_ring l
    have hRL' : R.L = L := hRL
    rw [hc, ← hRL'] at h1
    rw [← h1]
    field_simp
  refine ⟨hε, ?_⟩
  rw [hε]
  exact R.phase_under_tick h hh0 hhL E

/-- **The slip of a string against the body** (Sec. IV.C).  In a free tick the global phase of
every string changes by the body's change `Δb` and by the turn `E_st_c/ℏ` of the rest of its
energy, one way or the other (`hwith`).  The statement holds for every `E_s`, every `Δb` and either
way of the turn.  The first part: the string parts from the body by `E_st_c/ℏ` per tick one way
or the other, `turn E_s − Δb = ±E_st_c/ℏ`.  The second part: where `E_s = 0`, the string holding
the body's energy alone, it does not part from the body.  The third part: for every phase `θ` of
the body and every amplitude `ε`, the tick keeps the string's phase against the body's
(`Law.keepsAgainstBody (turn E_s) Δb ε θ`, the condition of `P1.carriers_hold_phase` at the
energy `E_s`) exactly when `Law.keepsPhase (E_st_c/ℏ) ε` (`Law.keepsAgainstBody_either`).  The
fourth part: the tick that changes the string's phase by `turn E_s` and the body's by `Δb`, and
adds to the string the amplitude `ε` at the body's phase after the tick, leaves the string's phase
`φ` against the body unchanged, the new phase being `φ + Δb` with a positive amplitude, exactly
when the tick of the slip keeps the phase `φ − θ`, `Law.keepsPhaseAt (E_st_c/ℏ) ε (φ − θ)`, for
every `θ`, `φ` and `ε`; or, where the string's own turn goes the other way, exactly when it keeps
the mirror phase `θ − φ` (`Law.kept_against_body`, `Law.keepsPhaseAt_neg`).  Sec. IV.C: "Whether
the string keeps the body's phase depends on how its own global phase moves against the body's."
"The body's energy on the string changes the string's phase and the body's together, so the two
part only by what the rest of the string's energy `E_s` does: `E_st_c/ℏ` per tick, whichever way
it turns the phase."  "A string that held the body's energy alone would not slip."  Data availability: "The
body's energy on a string changes the string's phase and the body's together."
`phase_against_body` follows the string's phase against the body under the ticks of this slip.
Sources: the change of a string's phase with the body's (Postulate 1, with Sec. II's definition
of energy). -/
theorem slip_against_body (R : Reg) (turn : ℝ → ℝ) (Δb : ℝ)
    (hwith : P1.phase_with_body R turn Δb) :
    ∀ Es : ℝ,
      (turn Es - Δb = Es * R.tc / R.ℏ ∨ turn Es - Δb = -(Es * R.tc / R.ℏ)) ∧
      (Es = 0 → turn Es - Δb = 0) ∧
      (∀ θ ε : ℝ, Law.keepsAgainstBody (turn Es) Δb ε θ ↔ Law.keepsPhase (Es * R.tc / R.ℏ) ε) ∧
      ((∀ θ φ ε : ℝ, (∃ r : ℝ, 0 < r ∧
          Real.cos (φ + turn Es) + ε * Real.cos (θ + Δb) = r * Real.cos (φ + Δb) ∧
          Real.sin (φ + turn Es) + ε * Real.sin (θ + Δb) = r * Real.sin (φ + Δb)) ↔
        Law.keepsPhaseAt (Es * R.tc / R.ℏ) ε (φ - θ)) ∨
       (∀ θ φ ε : ℝ, (∃ r : ℝ, 0 < r ∧
          Real.cos (φ + turn Es) + ε * Real.cos (θ + Δb) = r * Real.cos (φ + Δb) ∧
          Real.sin (φ + turn Es) + ε * Real.sin (θ + Δb) = r * Real.sin (φ + Δb)) ↔
        Law.keepsPhaseAt (Es * R.tc / R.ℏ) ε (θ - φ))) := by
  intro Es
  rcases hwith Es with h | h
  · have hΔ : turn Es = Es * R.tc / R.ℏ + Δb := by rw [h]; ring
    refine ⟨Or.inl (by rw [hΔ]; ring), fun h0 => by rw [hΔ, h0]; ring,
      fun θ ε => Law.keepsAgainstBody_either _ _ _ ε θ (Or.inl h), Or.inl fun θ φ ε => ?_⟩
    rw [hΔ, ← (Law.kept_against_body θ (Es * R.tc / R.ℏ) Δb ε).2.1 φ]
  · have hΔ : turn Es = -(Es * R.tc / R.ℏ) + Δb := by rw [h]; ring
    refine ⟨Or.inr (by rw [hΔ]; ring), fun h0 => by rw [hΔ, h0]; ring,
      fun θ ε => Law.keepsAgainstBody_either _ _ _ ε θ (Or.inr h), Or.inr fun θ φ ε => ?_⟩
    rw [hΔ, (Law.kept_against_body θ (-(Es * R.tc / R.ℏ)) Δb ε).2.1 φ, Law.keepsPhaseAt_neg,
      neg_sub]

/-- **The string's phase against the body under the ticks** (Sec. IV.C).  In a free tick the
global phase of every string changes by the body's change `Δb` and by the turn `E_st_c/ℏ` of the
rest of its energy, one way or the other (`hwith`), and the tick adds to the string the
amplitude `ε` of the body's share at the body's phase after the tick.  The statement holds for
every `E_s`, every `Δb` and either way of the turn.  The first part: `ε = h/L`, since the share's
parts add
up to its amplitude `h` (`hparts`) and a largest ring has `L` cells (`Horizon.card_ring`), as in
`carriers_exact`.  For every `E_s` the slip is `turn E_s − Δb`, which is `E_st_c/ℏ` one way
or the other (`slip_against_body`).  The second part: the tick of the premise takes the string's
phase against the body from `φ − θ` to `Law.tickPhase (turn E_s − Δb) ε (φ − θ)`, with a positive
amplitude, for every phase `θ` of the body and `φ` of the string (`Law.tickPhase_against_body`).
The third part: with the same slip at every tick, the phase against the body after `k` ticks is
the `k`-th iterate of that map, whatever the body's changes `Δb' 0, Δb' 1, …` in the ticks are
(`Law.ticks_against_body`).  The repeated tick takes the phase that one tick gives as the phase
before the next, at unit amplitude each time, as in `Law.tick_converges`.  The fourth part:
where the added amplitude is smaller than the size of the sine of the slip, `ε < |sin(E_st_c/ℏ)|`, the tick keeps no phase
against the body (`Law.keepsPhaseAt`), and for every phase `ψ` against the body the phase after
the tick differs from `ψ` by an angle whose sine has the sign of the slip's sine, so the phase
against the body moves the same way at every tick (`Law.phase_slips`,
`Law.tickPhase_spec`).  The fifth part, inside the range: where `|sin(E_st_c/ℏ)| < ε` and
`cos(E_st_c/ℏ) > 0`, the tick keeps a phase `ψ₀` against the body (`Law.kept_phases`), and from
every phase strictly between `−π − ψ₀` and `π − ψ₀` the repeated tick converges to `ψ₀`
(`Law.tick_converges`).  The two conditions are the same whichever way the string's own turn
goes.  Neither part treats the edge of the range, `|sin(E_st_c/ℏ)| = ε` with `cos(E_st_c/ℏ) > 0`,
where the tick keeps a phase against the body (`Law.steady_phase_all_turns`,
`Law.keepsPhase_iff_kept`, `Law.keepsAgainstBody_either`) and no convergence is stated, or the slips
within `arcsin ε` of an odd number of half turns, where `|sin(E_st_c/ℏ)| ≤ ε` and `cos(E_st_c/ℏ) <
0`.  At the slips within `arcsin ε` of an odd number of half turns, which are outside the range, the
tick keeps no phase against the body (`Law.keepsPhase_iff_kept`, `Law.keepsAgainstBody_either`), and
no statement gives the way in which the phase moves.  Of the first sentence quoted below, the files
prove that the tick keeps no phase at any slip outside the range, and that the phase moves the same
way at every tick where `ε < |sin(E_st_c/ℏ)|`.  `phase_under_tick`
states the last two parts for a tick with a given turn `Et_c/ℏ`.  Sec. IV.C: "Where the slip per
tick is larger, the global phase slips at every tick and the string takes no phase from the
body."  "Where it is smaller, the ticks draw the global phase to a phase that they leave
unchanged, as the Lean files also prove."  Data availability: "From these the files derive the
rule by which a string carries that information, and they prove that the ticks draw the
string's phase to a phase that holds."  Sources: the change of a string's phase with the body's
and the share's parts per tick (Postulate 1, with Sec. II's definition of energy); Sec. II's
largest ring of `L` cells (the structure `Horizon`); and the conditions: `R.L = L` and
`0 < h < L`. -/
theorem phase_against_body (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (h ε : ℝ) (hrange : Condition.share_below_L R h) (hparts : P1.share_in_parts H h ε)
    (turn : ℝ → ℝ) (Δb : ℝ) (hwith : P1.phase_with_body R turn Δb) :
    ε = h / R.L ∧ ∀ Es : ℝ,
      (∀ θ φ : ℝ, ∃ r : ℝ, 0 < r ∧
        Real.cos (φ + turn Es) + ε * Real.cos (θ + Δb) =
          r * Real.cos (Law.tickPhase (turn Es - Δb) ε (φ - θ) + (θ + Δb)) ∧
        Real.sin (φ + turn Es) + ε * Real.sin (θ + Δb) =
          r * Real.sin (Law.tickPhase (turn Es - Δb) ε (φ - θ) + (θ + Δb))) ∧
      (∀ (Δb' : ℕ → ℝ) (θ₀ ψ : ℝ) (k : ℕ), ∃ r : ℝ, 0 < r ∧
        Real.cos (((Law.tickPhase (turn Es - Δb) ε)^[k] ψ + (θ₀ + ∑ i ∈ Finset.range k, Δb' i)) +
            ((turn Es - Δb) + Δb' k)) +
            ε * Real.cos ((θ₀ + ∑ i ∈ Finset.range k, Δb' i) + Δb' k) =
          r * Real.cos ((Law.tickPhase (turn Es - Δb) ε)^[k + 1] ψ +
            (θ₀ + ∑ i ∈ Finset.range (k + 1), Δb' i)) ∧
        Real.sin (((Law.tickPhase (turn Es - Δb) ε)^[k] ψ + (θ₀ + ∑ i ∈ Finset.range k, Δb' i)) +
            ((turn Es - Δb) + Δb' k)) +
            ε * Real.sin ((θ₀ + ∑ i ∈ Finset.range k, Δb' i) + Δb' k) =
          r * Real.sin ((Law.tickPhase (turn Es - Δb) ε)^[k + 1] ψ +
            (θ₀ + ∑ i ∈ Finset.range (k + 1), Δb' i))) ∧
      (ε < |Real.sin (Es * R.tc / R.ℏ)| →
        ∀ ψ : ℝ, ¬ Law.keepsPhaseAt (turn Es - Δb) ε ψ ∧
          0 < Real.sin (turn Es - Δb) * Real.sin (Law.tickPhase (turn Es - Δb) ε ψ - ψ)) ∧
      (|Real.sin (Es * R.tc / R.ℏ)| < ε → 0 < Real.cos (Es * R.tc / R.ℏ) →
        ∃ ψ₀ : ℝ, Law.keepsPhaseAt (turn Es - Δb) ε ψ₀ ∧
          ∀ ψ : ℝ, -Real.pi - ψ₀ < ψ → ψ < Real.pi - ψ₀ →
            Tendsto (fun k => (Law.tickPhase (turn Es - Δb) ε)^[k] ψ) atTop (𝓝 ψ₀)) := by
  obtain ⟨hh0, hhL⟩ := hrange
  have hLpos := R.L_pos
  -- a largest ring has `L` cells, so each tick adds the amplitude `h/L`
  have hε : ε = h / R.L := by
    obtain ⟨l⟩ := H.exists_ring
    have h1 : ((Fintype.card {x // x ∈ H.cells l} : ℕ) : ℝ) * ε = h := hparts l
    have hc : Fintype.card {x // x ∈ H.cells l} = L := H.card_ring l
    have hRL' : R.L = L := hRL
    rw [hc, ← hRL'] at h1
    rw [← h1]
    field_simp
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hh0 hLpos
  have hε1 : ε < 1 := by rw [hε, div_lt_one hLpos]; exact hhL
  refine ⟨hε, fun Es => ?_⟩
  -- the slip is `E_st_c/ℏ` one way or the other, so its sine and cosine are known
  have hslip : turn Es - Δb = Es * R.tc / R.ℏ ∨ turn Es - Δb = -(Es * R.tc / R.ℏ) := by
    rcases hwith Es with h1 | h1
    · left; rw [h1]; ring
    · right; rw [h1]; ring
  have hsin : |Real.sin (turn Es - Δb)| = |Real.sin (Es * R.tc / R.ℏ)| := by
    rcases hslip with h1 | h1
    · rw [h1]
    · rw [h1, Real.sin_neg, abs_neg]
  have hcos : Real.cos (turn Es - Δb) = Real.cos (Es * R.tc / R.ℏ) := by
    rcases hslip with h1 | h1
    · rw [h1]
    · rw [h1, Real.cos_neg]
  refine ⟨fun θ φ => ?_, fun Δb' θ₀ ψ k => Law.ticks_against_body _ ε hε0 hε1 Δb' θ₀ ψ k,
    fun hout ψ => ?_, fun hin hc => ?_⟩
  · have e : turn Es = (turn Es - Δb) + Δb := by ring
    have h1 := Law.tickPhase_against_body φ θ (turn Es - Δb) Δb ε hε0 hε1
    rwa [← e] at h1
  · rw [← hsin] at hout
    obtain ⟨-, -, hnk, hturn⟩ := Law.phase_slips _ _ hε0 hout ψ
    obtain ⟨⟨r, hr, hc, hs⟩, -, -⟩ := Law.tickPhase_spec (turn Es - Δb) ε ψ hε0 hε1
    exact ⟨hnk, hturn r _ hr hc hs⟩
  · rw [← hsin] at hin
    rw [← hcos] at hc
    set ψ₀ := Real.arcsin (Real.sin (turn Es - Δb) / ε) with hψ₀
    refine ⟨ψ₀, ?_, fun ψ h1 h2 => Law.tick_converges _ _ ψ₀ hε0 hε1 hin hc hψ₀ ψ h1 h2⟩
    exact (Law.kept_phases _ _ ψ₀ hε0 hε1 hin hc hψ₀ ψ₀).2 ⟨0, Or.inl (by push_cast; ring)⟩

/-- **The carriers' fraction at leading order** (Sec. IV.C, Eq. (b)): the exact fraction of
`carriers_exact`, `b = (1 − e^{−L arcsin(h/L)})(1 + (e^{L arcsin(h/L)} + 1)/(e^{2πL} − 1))`
(`hb`), where `h ≤ L/2`, is at least `1 − e^{−h}`, the fraction of Eq. (b), and exceeds
`1 − e^{−h}` by at most the fraction `(h/L)² + 5e^{−3πL/2}` of it, and by at most
`h((h/L)² + 5e^{−3πL/2})` (`Law.fraction_leading_order`, which takes `h ≤ L/2` for all three
parts).  Eq. (b) is the paper's step at leading
order (Sec. IV.C: "To leading order in `1/L` the share can therefore turn the string's global
phase by at most `h/L` per tick."), and this result bounds its error.  The term `(h/L)²` bounds what the
step changes in the first range's threshold, and the term `5e^{−3πL/2}` bounds the strings whose
turn lies near one or more whole turns, which the step leaves out.  So much the step
`Approx.carriers_leading` changes `b`, as `G_leading_order` bounds what the step
`Approx.count_density` changes in `G`.  Sources: the carriers' exact fraction (`Derived`,
`carriers_exact`); Postulate 2's fourth clause, which gives the count's `4 ≤ L`
(`Horizon.four_le`); and the conditions: `R.L = L`, `h > 0` and `h/L ≤ 1/2`. -/
theorem carriers_leading_order (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (b h : ℝ) (hh : Condition.pos h) (hhalf : Condition.at_most_half (h / R.L))
    (hb : Derived.carriers_exact R b h) :
    0 ≤ b - (1 - Real.exp (-h)) ∧
    b - (1 - Real.exp (-h)) ≤
      ((h / R.L) ^ 2 + 5 * Real.exp (-(3 * Real.pi / 2 * R.L))) * (1 - Real.exp (-h)) ∧
    b - (1 - Real.exp (-h)) ≤
      h * ((h / R.L) ^ 2 + 5 * Real.exp (-(3 * Real.pi / 2 * R.L))) := by
  have hh0 : 0 < h := hh
  have hLpos := R.L_pos
  -- the count's `4 ≤ L`
  have hL1 : (1 : ℝ) ≤ R.L := by
    have hL' : 4 ≤ L := H.four_le
    have hRL' : R.L = L := hRL
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'
    rw [hRL']
    linarith
  have hhL : h ≤ R.L / 2 := by
    have h1 : h / R.L ≤ 1 / 2 := hhalf
    rw [div_le_iff₀ hLpos] at h1
    linarith
  exact Law.fraction_leading_order R.L h b hL1 hh0.le hhL hb

/-- **The galactic law, Eq. (law)** (Sec. IV.C), from its sources, with the carriers' fraction
and the amplitude of the body's share at leading order in `1/L`: about all the
mass `M` inside a sphere of radius `r`, the acceleration is `a = g_N/(1 − e^{−√(g_N/a₀)})` with
`g_N = GM/r²` and `a₀ = (1 − ln 2)c²/(2 ln 2 R_Λ)`, `R_Λ = √(3/Λ)`; Newton's mean share is
Eq. (newton) at `g_N`; and the mean share is `κT` with `κ = 2k_B ln 2`
(`Reg.radial_acceleration_relation`).  Sources: `G` (`Derived`, Jacobson); the constant
`Λ = 3/R_Λ²` (`Derived`); the thermal horizons, the cosmological one and those of `g_N` and of `a`
(thermodynamics); a body's energy held by its carriers (Postulate 1); the strings' energies spread
at the horizon's temperature, for the mean and for the fraction above an energy, and equipartition
(thermodynamics); the amplitude of the body's share, against that of the string's own matter,
to leading order in `1/L` and with the body's part of the strings' mean matter neglected
(`Approx`, `hh`;
`share_amplitude` derives the exact amplitude, `share_leading_order` bounds the step in `h`, and `law_whole_bits` bounds what it
changes in the law); the carriers as the strings of energy at
most `hℏ/(Lt_c)`, the
leading order in `1/L` of the rule that `carriers_exact` derives (`Approx`, `hb`;
`carriers_leading_order` and `law_bounds` bound the step); and the conditions: `M, r, a > 0`, `r_h` the radius of the horizon, and the carrier fraction. -/
theorem galactic_law (R : Reg) (G Λ rh M r a TdS TN Ta εs h b Ncar εc κ : ℝ)
    (above : ℝ → ℝ) (hM : Condition.pos M) (hr : Condition.pos r) (ha : Condition.pos a)
    (hJ : Derived.jacobson_G R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hrh : Condition.horizon_radius R G Λ rh)
    (I1dS : Thermo.horizon_thermal R (-R.gSdS G 0 Λ rh) TdS)
    (I1N : Thermo.horizon_thermal R (G * M / r ^ 2) TN) (I1a : Thermo.horizon_thermal R a Ta)
    (hGibbs : Thermo.energies_thermal R TdS εs above)
    (hh : Approx.share_amplitude R h TN εs)
    (hb : Approx.carriers_leading R b h above)
    (hcar : P1.energy_in_carriers R M Ncar εc) (hNcar : Condition.carrier_fraction R b Ncar r)
    (hκ : Thermo.equipartition κ εc Ta) (hκN : Thermo.equipartition κ (M * R.c ^ 2 / R.Ns r) TN) :
    Derived.galactic_law R a (G * M / r ^ 2) ∧
    R.a0 = (1 - R.ln2) * R.c ^ 2 / (2 * R.ln2 * Real.sqrt (3 / Λ)) ∧
    M * R.c ^ 2 = 2 * R.Ns r * (R.kB * TN * R.ln2) ∧ κ = 2 * R.kB * R.ln2 := by
  have I1' := R.thermal_lap G Λ rh TdS hdS hrh.1 hrh.2 I1dS
  have hNs : 0 < R.Ns r := by
    reg_facts R; have hr' : 0 < r := hr
    rw [R.bulk_counts r]; unfold Reg.n; positivity
  have hκN' : M * R.c ^ 2 = R.Ns r * (κ * TN) := by
    have h : M * R.c ^ 2 / R.Ns r = κ * TN := hκN
    rw [← h]; field_simp
  -- the threshold's survival function: to leading order in `1/L` a string's phase does not hold
  -- against a share of amplitude `x` when its energy exceeds `xℏ/(Lt_c)`, and the Gibbs spread
  -- makes it `e^{−x}`
  have hME : ∀ x, 0 ≤ x → (fun y => above (y * (R.ℏ / (R.L * R.tc)))) x = Real.exp (-x) :=
    R.threshold_from_spread TdS above I1' hGibbs.2
  -- the carriers at leading order, with the amplitude of the share
  have hb' : b = 1 - above (Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs) *
      (R.ℏ / (R.L * R.tc))) := by
    have h0 : h = Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs) := hh
    have h1 : b = 1 - above (h * (R.ℏ / (R.L * R.tc))) := hb
    rw [h0] at h1
    exact h1
  exact R.radial_acceleration_relation G hJ Λ hdS TdS I1' εs hGibbs.1 M r hM hr TN I1N a Ta
    ha I1a (fun y => above (y * (R.ℏ / (R.L * R.tc)))) hME b hb' Ncar εc κ hcar hNcar hκ hκN'

/-- **The law with the carriers' exact fraction, and Eq. (law) as its leading order**
(Sec. IV.C).  The acceleration is `a = g_N/b`, Eq. (share) (`hab`, `carriers_share`); the
carriers are the exact fraction
`b = (1 − e^{−L arcsin(h/L)})(1 + (e^{L arcsin(h/L)} + 1)/(e^{2πL} − 1))` (`hb`,
`carriers_exact`); and the amplitude of the share, to leading order in `1/L` and with the
body's part of the strings' mean matter neglected, is
`h = √(g_N/a₀)` (`hh`, `Approx.share_amplitude`, with Eq. (f), `hf`).
So the acceleration is `g_N` over that fraction at `h = √(g_N/a₀)`: the first part.  It is at
least `g_N/((1 − e^{−h/√(1 − (h/L)²)})(1 + 4e^{−3πL/2}))` and at most `g_N/(1 − e^{−h})`, the
acceleration of Eq. (law): the second and third parts (`Law.law_bounds`).  The fourth part:
where `h ≤ L/2` it falls short of the acceleration of Eq. (law) by at most the fraction
`(h/L)² + 5e^{−3πL/2}` of it.  So much the step `Approx.carriers_leading` changes the law that
`galactic_law` states.  The bounds are those of the carriers' fraction alone: `a = g_N/b` is
taken as `carriers_share` derives it, with `G` from the count at leading order
(`Derived.jacobson_G`), and the amplitude of the share is taken at leading order, a step that
`share_leading_order` bounds in `h`.  `law_whole_bits` bounds what that step changes in the
law: it takes the exact amplitude of whole bits in place of `h = √(g_N/a₀)`.  Sources: Eq. (f),
the carriers' exact fraction and `a = g_N/b` (`Derived`); the amplitude of the body's share to
leading order in `1/L` (`Approx`, `hh`); Postulate 2's
fourth clause, which gives the count's `4 ≤ L` (`Horizon.four_le`); and the conditions `R.L = L`
and `0 < h < L`. -/
theorem law_bounds (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (gN a b h TN εs : ℝ) (hrange : Condition.share_below_L R h)
    (hh : Approx.share_amplitude R h TN εs)
    (hf : Derived.fill_fraction R gN TN εs)
    (hb : Derived.carriers_exact R b h) (hab : Derived.share_acceleration a gN b) :
    a = gN / ((1 - Real.exp (-(R.L * Real.arcsin (Real.sqrt (gN / R.a0) / R.L)))) *
      (1 + (Real.exp (R.L * Real.arcsin (Real.sqrt (gN / R.a0) / R.L)) + 1) /
        (Real.exp (2 * Real.pi * R.L) - 1))) ∧
    gN / ((1 - Real.exp (-(Real.sqrt (gN / R.a0) /
      Real.sqrt (1 - (Real.sqrt (gN / R.a0) / R.L) ^ 2)))) *
        (1 + 4 * Real.exp (-(3 * Real.pi / 2 * R.L)))) ≤ a ∧
    a ≤ gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) ∧
    (Real.sqrt (gN / R.a0) / R.L ≤ 1 / 2 →
      (1 - (Real.sqrt (gN / R.a0) / R.L) ^ 2 - 5 * Real.exp (-(3 * Real.pi / 2 * R.L))) *
        (gN / (1 - Real.exp (-Real.sqrt (gN / R.a0)))) ≤ a) := by
  obtain ⟨hh0, hhL⟩ := hrange
  -- the count's `4 ≤ L`
  have hL1 : (1 : ℝ) ≤ R.L := by
    have hL' : 4 ≤ L := H.four_le
    have hRL' : R.L = L := hRL
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'
    rw [hRL']
    linarith
  -- the amplitude of the share is `√(g_N/a₀)`
  have hh' : h = Real.sqrt (gN / R.a0) := by
    have h1 : h = Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs) := hh
    have h2 : 2 * R.kB * TN * R.ln2 / R.matter εs = gN / R.a0 := hf
    rw [h1, h2]
  -- `g_N > 0`, since the amplitude is positive
  have hgN : 0 < gN := by
    have hpos : 0 < gN / R.a0 := by
      by_contra hneg
      push Not at hneg
      rw [hh', Real.sqrt_eq_zero_of_nonpos hneg] at hh0
      exact lt_irrefl 0 hh0
    have h3 := mul_pos hpos R.a0_pos
    rwa [div_mul_cancel₀ _ R.a0_pos.ne'] at h3
  have hb' : b = (1 - Real.exp (-(R.L * Real.arcsin (h / R.L)))) *
      (1 + (Real.exp (R.L * Real.arcsin (h / R.L)) + 1) /
        (Real.exp (2 * Real.pi * R.L) - 1)) := hb
  have hab' : a = gN / b := hab
  obtain ⟨h1, h2, h3⟩ := Law.law_bounds gN R.L h a b hgN hL1 hh0 hhL hb' hab'
  rw [hh'] at h1 h2 h3 hb'
  exact ⟨by rw [hab', hb'], h1, h2, h3⟩

/-- **The law with the exact amplitude of whole bits, against Eq. (law)** (Sec. IV.C): what the
step from the exact amplitude of the body's share to `h = √(g_N/a₀)` changes in the
acceleration.  The acceleration is `a = g_N/b`, Eq. (share) (`hab`, `carriers_share`); the
carriers are the exact fraction
`b = (1 − e^{−L arcsin(h/L)})(1 + (e^{L arcsin(h/L)} + 1)/(e^{2πL} − 1))` (`hb`,
`carriers_exact`); and `h` is the exact amplitude of the share at a string of `L` bits (`hh`,
`share_amplitude` on a largest ring, which has `L` cells, `Horizon.card_ring`), with
`0 < h < L`.  Write `u_o = u − Mc²/R` for the string's own matter, with `R = L²/4 − L/2 + 1`
the register's number of largest rings (`Reg.ownMatter`),
`f_o = E/u_o`, `f = E/u = g_N/a₀` (`hf`, Eq. (f)) and `a_law = g_N/(1 − e^{−√f})`, the
acceleration of Eq. (law).  The amplitude `h` is that of the whole bits that the share fills
against that of the rest of the string's bits, so `f_o − δ < h² ≤ f_o` with
`δ = (1 + f_o)²/L` (`share_leading_order`), at every share.  Eq. (law) takes the fraction `f`,
with the body's part of `u` neglected, where the count has `f_o`, and `f/f_o = u_o/u`.  The
first part: where `√f_o ≤ L/2`, the acceleration is at least
`√(u_o/u)(1 − (√f_o/L)² − 5e^{−3πL/2}) a_law`.  The exact fraction increases with `h`
(`Law.carriers_fraction_mono`) and `h ≤ √f_o`, so `a` is at least the acceleration with the
fraction at `√f_o`, which `law_bounds` bounds; and Eq. (law) at `f_o` has at most `√(f_o/f)`
times the carriers that it has at `f`, since `1 − e^{−t}` is concave in `t` and vanishes at
`t = 0` (`Law.one_sub_exp_concave`).  The second part: where `δ < f_o`, the acceleration is at
most `a_law/√(1 − δ/f_o)`.  The exact fraction is at least `1 − e^{−h}`, `h` exceeds
`√(f_o − δ)`, and by the same concavity `1 − e^{−h}` is at least
`√(1 − δ/f_o)(1 − e^{−√f_o})`, which is at least `√(1 − δ/f_o)(1 − e^{−√f})`.  The third part:
where `2δ ≤ f_o`, the acceleration is at most `(1 + δ/f_o) a_law` (`Law.law_whole_bits`).  Here
`δ/f_o = (1 + f_o)²/(L·f_o)`, which is `(1/f_o + 2 + f_o)/L`, and `u_o/u` is one less the
body's fraction of all the matter inside the horizon (`share_leading_order`,
`Numerics.body_fraction`).  So much the two steps together, `Approx.share_amplitude` and
`Approx.carriers_leading`, change the law that `galactic_law` states: where `√f_o ≤ L/2` and
`δ < f_o`, the acceleration with the exact fraction at the exact amplitude lies between
`√(u_o/u)(1 − (√f_o/L)² − 5e^{−3πL/2}) a_law` and `a_law/√(1 − δ/f_o)`.  As in `law_bounds`,
`a = g_N/b` is taken as `carriers_share` derives it, with `G` from the count at leading order
(`Derived.jacobson_G`).  Sources: Eq. (f), the exact amplitude of the body's share, the
carriers' exact fraction and `a = g_N/b` (`Derived`); Postulate 2's fourth clause, which gives
the count's `4 ≤ L` (`Horizon.four_le`); and the conditions `R.L = L`, `0 < h < L` and `M > 0`.
Sec. IV.C: the body's share fills the fraction `E/(E+u)` of the string's bits "to within one
bit".  "That part is the body's fraction of all the matter inside the horizon, `4×10⁻¹²` for `10¹¹M_⊙`, and we neglect it."  Data availability: "The three steps at leading order, the count's density, the share's amplitude,
and the carriers' fraction, are named as such, with their errors bounded in the files." -/
theorem law_whole_bits (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (gN a b h M TN εs : ℝ) (hM : Condition.pos M) (hrange : Condition.share_below_L R h)
    (hh : Derived.share_amplitude_exact R L h M TN εs) (hf : Derived.fill_fraction R gN TN εs)
    (hb : Derived.carriers_exact R b h) (hab : Derived.share_acceleration a gN b) :
    (Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) / R.L ≤ 1 / 2 →
      Real.sqrt (R.ownMatter εs M / R.matter εs) *
          (1 - (Real.sqrt (2 * R.kB * TN * R.ln2 / R.ownMatter εs M) / R.L) ^ 2 -
            5 * Real.exp (-(3 * Real.pi / 2 * R.L))) *
        (gN / (1 - Real.exp (-Real.sqrt (gN / R.a0)))) ≤ a) ∧
    ((1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L
        < 2 * R.kB * TN * R.ln2 / R.ownMatter εs M →
      a ≤ gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) /
        Real.sqrt (1 - (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L /
          (2 * R.kB * TN * R.ln2 / R.ownMatter εs M))) ∧
    (2 * ((1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L)
        ≤ 2 * R.kB * TN * R.ln2 / R.ownMatter εs M →
      a ≤ (1 + (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L /
          (2 * R.kB * TN * R.ln2 / R.ownMatter εs M)) *
        (gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))))) := by
  reg_facts R
  have hM' : 0 < M := hM
  obtain ⟨hh0, hhL⟩ := hrange
  have hRL' : R.L = L := hRL
  -- the count's `4 ≤ L`
  have hL1 : (1 : ℝ) ≤ R.L := by
    have hL' : 4 ≤ L := H.four_le
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL'
    rw [hRL']
    linarith
  have hLpos := R.L_pos
  have ha0 := R.a0_pos
  -- Eq. (f): the body's energy per string, in units of the matter a string holds on average, is `g_N/a₀`
  have hff : 2 * R.kB * TN * R.ln2 / R.matter εs = gN / R.a0 := hf
  -- the exact amplitude on a string of `L` bits: `f_o − (1 + f_o)²/L < h² ≤ f_o`
  obtain ⟨huo, hE, hhi, hlo, -⟩ :=
    Law.share_leading_order L (2 * R.kB * TN * R.ln2) (R.ownMatter εs M) h hh
  rw [← hRL'] at hlo
  -- the strings' mean matter is the own matter and the body's part, over the register's rings
  have hR : 0 < R.L ^ 2 / 4 - R.L / 2 + 1 := by nlinarith [sq_nonneg (R.L - 1)]
  have hpart : 0 < M * R.c ^ 2 / (R.L ^ 2 / 4 - R.L / 2 + 1) := by positivity
  have hown : R.ownMatter εs M = R.matter εs - M * R.c ^ 2 / (R.L ^ 2 / 4 - R.L / 2 + 1) := rfl
  have hu : 0 < R.matter εs := by linarith
  have hle : R.ownMatter εs M ≤ R.matter εs := by linarith
  -- the share is positive, since the amplitude is
  have hfo : 0 < 2 * R.kB * TN * R.ln2 / R.ownMatter εs M := lt_of_lt_of_le (by positivity) hhi
  have hEpos : 0 < 2 * R.kB * TN * R.ln2 := by
    have h3 := mul_pos hfo huo
    rwa [div_mul_cancel₀ _ huo.ne'] at h3
  -- Eq. (law) takes `f = g_N/a₀ ≤ f_o`, with `f/f_o = u_o/u`
  have hfpos : 0 < gN / R.a0 := by rw [← hff]; exact div_pos hEpos hu
  have hffo : gN / R.a0 ≤ 2 * R.kB * TN * R.ln2 / R.ownMatter εs M := by
    rw [← hff]
    exact div_le_div_of_nonneg_left hEpos.le huo hle
  have hgen : ∀ E u uo : ℝ, 0 < E → 0 < u → 0 < uo → E / u / (E / uo) = uo / u := by
    intro E u uo hE hu huo
    field_simp
  have hratio : gN / R.a0 / (2 * R.kB * TN * R.ln2 / R.ownMatter εs M)
      = R.ownMatter εs M / R.matter εs := by
    rw [← hff]
    exact hgen _ _ _ hEpos hu huo
  have hgN : 0 < gN := by
    have h3 := mul_pos hfpos ha0
    rwa [div_mul_cancel₀ _ ha0.ne'] at h3
  have hδ : 0 < (1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L := by
    have h1 : 0 < 1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M := by linarith
    exact div_pos (pow_pos h1 2) hLpos
  have hb' : b = (1 - Real.exp (-(R.L * Real.arcsin (h / R.L)))) *
      (1 + (Real.exp (R.L * Real.arcsin (h / R.L)) + 1) /
        (Real.exp (2 * Real.pi * R.L) - 1)) := hb
  have hab' : a = gN / b := hab
  have key := Law.law_whole_bits gN R.L (gN / R.a0)
    (2 * R.kB * TN * R.ln2 / R.ownMatter εs M)
    ((1 + 2 * R.kB * TN * R.ln2 / R.ownMatter εs M) ^ 2 / R.L) h a b hgN hL1 hh0 hhL hδ hfpos
    hffo hlo hhi hb' hab'
  rw [hratio] at key
  exact key

/-- **Near the body** (Sec. IV.C): with `h = √(g_N/a₀)`, the acceleration of the law, Eq. (law)
(`hlaw`), exceeds Newton's by `g_N e^{−h}/(1 − e^{−h})`, more than `g_N e^{−h}`, and
`a − g_N(1 + e^{−h}) = g_N e^{−2h}/(1 − e^{−h})`: Newton's law returns exponentially.  The share
itself, `b = 1 − e^{−h}` with `1 − b < 1/h`, is `carriers_near`, and that the fraction is smaller
where `g_N` is larger is `departure_falls` and, about a body, inside an orbit, `departure_inward`.
Sources: the law (`Derived`, `galactic_law`); the condition `g_N > 0`. -/
theorem near_limit (R : Reg) (a gN : ℝ) (hgN : Condition.pos gN)
    (hlaw : Derived.galactic_law R a gN) :
    a - gN = gN * (Real.exp (-Real.sqrt (gN / R.a0)) / (1 - Real.exp (-Real.sqrt (gN / R.a0)))) ∧
    gN * Real.exp (-Real.sqrt (gN / R.a0)) < a - gN ∧
    a - gN * (1 + Real.exp (-Real.sqrt (gN / R.a0))) =
      gN * Real.exp (-Real.sqrt (gN / R.a0)) ^ 2 / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := by
  have hh : 0 < Real.sqrt (gN / R.a0) := Real.sqrt_pos.2 (div_pos hgN R.a0_pos)
  have hlaw' : a = gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := hlaw
  rw [hlaw']
  exact Law.near_limit gN _ hgN hh

/-- **Near the body nearly every string carries the body's information** (Sec. IV.C: "Near the body
nearly every string carries the body's information, `b → 1` (below), and Eq. (share) tends to
Newton's law").  With `h = √(g_N/a₀)`, the first part: where the acceleration is `g_N/b`
(`share_acceleration`) and the law, Eq. (law) (`galactic_law`), holds at `g_N > 0`, the share is
`b = 1 − e^{−h}`.  The second part: `0 < 1 − b < √(a₀/g_N) = 1/h`, so nearly every string carries
the body's information where `g_N ≫ a₀`.  The excess of the acceleration over Newton's law, which
falls off exponentially, is `near_limit`.  Sources: `a = g_N/b` and the law (`Derived`); the
condition `g_N > 0`. -/
theorem carriers_near (R : Reg) (a gN b : ℝ) (hgN : Condition.pos gN)
    (hab : Derived.share_acceleration a gN b) (hlaw : Derived.galactic_law R a gN) :
    b = 1 - Real.exp (-Real.sqrt (gN / R.a0)) ∧ 0 < 1 - b ∧ 1 - b < Real.sqrt (R.a0 / gN) := by
  have hgN' : (0 : ℝ) < gN := hgN
  have hh : 0 < Real.sqrt (gN / R.a0) := Real.sqrt_pos.2 (div_pos hgN' R.a0_pos)
  have hx : Real.exp (-Real.sqrt (gN / R.a0)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hab' : a = gN / b := hab
  have hlaw' : a = gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := hlaw
  have hbeq : b = 1 - Real.exp (-Real.sqrt (gN / R.a0)) := by
    have hb : b ≠ 0 := by
      rintro rfl
      rw [div_zero] at hab'
      rw [hab'] at hlaw'
      have : 0 < gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := div_pos hgN' (by linarith)
      linarith
    have e : gN / b = gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := by rw [← hab', hlaw']
    have h1 : 1 - Real.exp (-Real.sqrt (gN / R.a0)) ≠ 0 := by linarith
    rw [div_eq_div_iff hb h1] at e
    exact (mul_left_cancel₀ hgN'.ne' (by linarith : gN * b = gN * _))
  refine ⟨hbeq, ?_, ?_⟩
  · rw [hbeq]; simp [Real.exp_pos]
  · -- `1 + h ≤ e^h`, so `e^{−h} < 1/h`
    rw [hbeq, sub_sub_cancel]
    have hinv : Real.sqrt (R.a0 / gN) = 1 / Real.sqrt (gN / R.a0) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    have h1 := Real.add_one_le_exp (Real.sqrt (gN / R.a0))
    have hp := Real.exp_pos (Real.sqrt (gN / R.a0))
    have : Real.exp (-Real.sqrt (gN / R.a0)) = 1 / Real.exp (Real.sqrt (gN / R.a0)) := by
      rw [Real.exp_neg, one_div]
    rw [this, hinv, div_lt_div_iff₀ hp hh]
    linarith

/-- **The departure from Newton's law is smaller where the field is larger** (Sec. IV.B: "departs
from Newton's by the fraction `e^{−h}/(1 − e^{−h})` with `h = √(g_N/a₀)`: `3×10⁻¹⁰²` at Neptune's
orbit, where `h = 234`, and less inside it").  At two Newtonian accelerations `0 < g₂ < g₁`, with
the law, Eq. (law) (`galactic_law`), at each, the fraction `(a − g_N)/g_N` by which the acceleration
exceeds Newton's is smaller at `g₁` than at `g₂`.  The fraction itself is `near_limit`; the
statement does not give the figure `3×10⁻¹⁰²`.  Sources: the law at the two accelerations
(`Derived`); the condition `g₂` between `0` and `g₁`. -/
theorem departure_falls (R : Reg) (a₁ a₂ g₁ g₂ : ℝ) (hg : Condition.between g₂ 0 g₁)
    (hlaw₁ : Derived.galactic_law R a₁ g₁) (hlaw₂ : Derived.galactic_law R a₂ g₂) :
    (a₁ - g₁) / g₁ < (a₂ - g₂) / g₂ := by
  obtain ⟨hg₂, hg₁₂⟩ := hg
  have ha0 := R.a0_pos
  have hg₁ : 0 < g₁ := lt_trans hg₂ hg₁₂
  -- the fraction is `x/(1 − x)` with `x = e^{−h}` in `(0, 1)`
  have frac : ∀ a g : ℝ, 0 < g → Derived.galactic_law R a g →
      (a - g) / g = Real.exp (-Real.sqrt (g / R.a0)) / (1 - Real.exp (-Real.sqrt (g / R.a0))) := by
    intro a g hg hl
    have hl' : a = g / (1 - Real.exp (-Real.sqrt (g / R.a0))) := hl
    have hh : 0 < Real.sqrt (g / R.a0) := Real.sqrt_pos.2 (div_pos hg ha0)
    have hx : Real.exp (-Real.sqrt (g / R.a0)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h1 : 1 - Real.exp (-Real.sqrt (g / R.a0)) ≠ 0 := by linarith
    rw [hl']
    field_simp
    ring
  rw [frac a₁ g₁ hg₁ hlaw₁, frac a₂ g₂ hg₂ hlaw₂]
  have hs : Real.sqrt (g₂ / R.a0) < Real.sqrt (g₁ / R.a0) :=
    Real.sqrt_lt_sqrt (div_pos hg₂ ha0).le (div_lt_div_of_pos_right hg₁₂ ha0)
  have hh₂ : 0 < Real.sqrt (g₂ / R.a0) := Real.sqrt_pos.2 (div_pos hg₂ ha0)
  have hx12 : Real.exp (-Real.sqrt (g₁ / R.a0)) < Real.exp (-Real.sqrt (g₂ / R.a0)) :=
    Real.exp_lt_exp.2 (by linarith)
  have hx2 : Real.exp (-Real.sqrt (g₂ / R.a0)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hx1 := Real.exp_pos (-Real.sqrt (g₁ / R.a0))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The departure from Newton's law about a body is smaller inside an orbit** (Sec. IV.B: "departs
from Newton's by the fraction `e^{−h}/(1 − e^{−h})` with `h = √(g_N/a₀)`: `3×10⁻¹⁰²` at Neptune's
orbit, where `h = 234`, and less inside it").  With Newton's field `g_N = GM/r²` at two radii
`0 < r₁ < r₂` and the law, Eq. (law) (`galactic_law`), at each, the fraction `(a − g_N)/g_N` is
smaller at the smaller radius `r₁` (`departure_falls`).  The statement does not give the figure
`3×10⁻¹⁰²`.  Sources: the law at the two radii (`Derived`); the conditions: `G, M > 0` and `r₁`
between `0` and `r₂`. -/
theorem departure_inward (R : Reg) (G M r₁ r₂ a₁ a₂ : ℝ) (hG : Condition.pos G)
    (hM : Condition.pos M) (hr : Condition.between r₁ 0 r₂)
    (hlaw₁ : Derived.galactic_law R a₁ (G * M / r₁ ^ 2))
    (hlaw₂ : Derived.galactic_law R a₂ (G * M / r₂ ^ 2)) :
    (a₁ - G * M / r₁ ^ 2) / (G * M / r₁ ^ 2) < (a₂ - G * M / r₂ ^ 2) / (G * M / r₂ ^ 2) := by
  obtain ⟨hr₁, hr₁₂⟩ := hr
  have hG' : (0 : ℝ) < G := hG
  have hM' : (0 : ℝ) < M := hM
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  refine departure_falls R a₁ a₂ _ _ ⟨by positivity, ?_⟩ hlaw₁ hlaw₂
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ hr₁₂ hr₁.le two_ne_zero)

/-- **Far from the body, Eq. (deep)** (Sec. IV.C): where `h = √(g_N/a₀) ≤ 1/2`, the acceleration of
the law, Eq. (law) (`hlaw`), lies within `a₀h³` of `√(a₀g_N) + g_N/2`.  At the zero-gravity
radius and beyond it, `h ≤ 1/2` at that radius gives the case (`pull_at_balance`,
`pull_beyond_balance`).  Sources: the law
(`Derived`, `galactic_law`); the conditions `g_N > 0` and `h ≤ 1/2`. -/
theorem deep_limit (R : Reg) (a gN : ℝ) (hgN : Condition.pos gN)
    (hh2 : Condition.at_most_half (Real.sqrt (gN / R.a0)))
    (hlaw : Derived.galactic_law R a gN) :
    Real.sqrt (R.a0 * gN) + gN / 2 - R.a0 * Real.sqrt (gN / R.a0) ^ 3 ≤ a ∧
    a ≤ Real.sqrt (R.a0 * gN) + gN / 2 + R.a0 * Real.sqrt (gN / R.a0) ^ 3 := by
  have ha0 := R.a0_pos
  have hgN' : 0 < gN := hgN
  have hh : 0 < Real.sqrt (gN / R.a0) := Real.sqrt_pos.2 (div_pos hgN' ha0)
  have hsq : Real.sqrt (gN / R.a0) ^ 2 = gN / R.a0 := Real.sq_sqrt (div_pos hgN' ha0).le
  -- `a₀h² = g_N` and `a₀h = √(a₀g_N)`
  have e1 : R.a0 * Real.sqrt (gN / R.a0) ^ 2 = gN := by
    rw [hsq]; field_simp
  have hnn : 0 ≤ R.a0 * Real.sqrt (gN / R.a0) := by positivity
  have e2 : Real.sqrt (R.a0 * gN) = R.a0 * Real.sqrt (gN / R.a0) := by
    have h : R.a0 * gN = (R.a0 * Real.sqrt (gN / R.a0)) ^ 2 := by
      rw [mul_pow, hsq]; field_simp
    rw [h, Real.sqrt_sq hnn]
  have hlaw' : a = gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := hlaw
  obtain ⟨hlo, hhi⟩ := Law.deep_limit R.a0 (Real.sqrt (gN / R.a0)) ha0 hh hh2
  rw [e1] at hlo hhi
  rw [hlaw', e2]
  exact ⟨hlo, hhi⟩

/-- **The baryonic Tully–Fisher relation, Eq. (btfr)** (Sec. IV.C): in the deep regime, where the
field is `√(a₀g_N)` with `g_N = GM/r²`, the speeds on circular orbits (`hv`, `rotation_curve`) obey
`v⁴ = a₀GM` at every radius: flat rotation curves.  Sources: the speeds on circular orbits
(`Derived`); the conditions `a₀, G, M, r > 0`. -/
theorem tully_fisher (a0 G M r : ℝ) (v : ℝ → ℝ) (ha0 : Condition.pos a0) (hG : Condition.pos G)
    (hM : Condition.pos M) (hr : Condition.pos r)
    (hv : Derived.circular_speeds (fun s => Real.sqrt (a0 * (G * M / s ^ 2))) v) :
    v r ^ 4 = a0 * G * M :=
  Law.tully_fisher a0 G M r (v r) ha0 hG hM hr (hv r hr)

/-- **The Tully–Fisher value bounds the speeds of the law at every radius** (Sec. VI: "In the deep
regime rotation curves are flat, with `v⁴ = a₀GM_baryon`, Eq. (btfr)"; Sec. IV.C).  At a radius
`r > 0` about a mass `M`, the field `a(r)` is that of Eq. (law) at `g_N = GM/r²` (`hlaw`,
`Derived.galactic_law`), and the speed on the circular orbit of radius `r` obeys `v² = a(r)r`
(`hv`, `circular_speeds`).  Then `v(r)⁴ = a₀GM (h/(1 − e^{−h}))²` with `h = √(GM/r²/a₀)`, and
`h/(1 + h) < 1 − e^{−h} < h` gives `a₀GM < v(r)⁴ < a₀GM(1 + h)²`: `v(r)⁴` exceeds `a₀GM` at every
radius, by a relative amount less than `(1 + h)² − 1`, which vanishes far from the body
(`tully_fisher_limit`).  The bound is not that of `deep_limit`, which holds where `h ≤ 1/2`; it
holds at every radius.  The statement does not state that the law holds about a galaxy, whose mass
is not a point.  Sources: the law and the speeds on circular orbits (`Derived`); the conditions
`G > 0`, `M > 0`, `r > 0`. -/
theorem tully_fisher_bound (R : Reg) (G M r : ℝ) (a v : ℝ → ℝ) (hG : Condition.pos G)
    (hM : Condition.pos M) (hr : Condition.pos r) (hv : Derived.circular_speeds a v)
    (hlaw : Derived.galactic_law R (a r) (G * M / r ^ 2)) :
    R.a0 * G * M < v r ^ 4 ∧
      v r ^ 4 < R.a0 * G * M * (1 + Real.sqrt (G * M / r ^ 2 / R.a0)) ^ 2 := by
  have hG' : (0 : ℝ) < G := hG
  have hM' : (0 : ℝ) < M := hM
  have hr' : (0 : ℝ) < r := hr
  have ha0 := R.a0_pos
  have hx : 0 < G * M / r ^ 2 / R.a0 := by positivity
  obtain ⟨h, hh⟩ : ∃ h, Real.sqrt (G * M / r ^ 2 / R.a0) = h := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ Real.sqrt_pos.2 hx
  have hh2 : h ^ 2 = G * M / r ^ 2 / R.a0 := hh ▸ Real.sq_sqrt hx.le
  have hvr := hv r hr'
  have hl : a r = G * M / r ^ 2 / (1 - Real.exp (-Real.sqrt (G * M / r ^ 2 / R.a0))) := hlaw
  rw [hl, hh] at hvr
  have hd0 : 0 < 1 - Real.exp (-h) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 hh0)
    rw [Real.exp_zero] at this
    linarith
  have hlt : 1 - Real.exp (-h) < h := by
    have := Real.add_one_lt_exp (neg_ne_zero.2 hh0.ne')
    linarith
  have hgt : h < (1 - Real.exp (-h)) * (1 + h) := by
    have h1 := Real.add_one_lt_exp hh0.ne'
    have h2 : Real.exp (-h) * Real.exp h = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : 0 < Real.exp (-h) := Real.exp_pos _
    nlinarith
  have e3 : G * M = R.a0 * (h ^ 2 * r ^ 2) := by
    rw [hh2]; field_simp
  have key : v r ^ 4 = R.a0 * G * M * (h / (1 - Real.exp (-h))) ^ 2 := by
    rw [show v r ^ 4 = (v r ^ 2) ^ 2 by ring, hvr, show R.a0 * G * M = R.a0 * (G * M) by ring,
      e3]
    field_simp
  obtain ⟨q, hq⟩ : ∃ q, h / (1 - Real.exp (-h)) = q := ⟨_, rfl⟩
  rw [hq] at key
  have hq1 : 1 < q := by rw [← hq, one_lt_div hd0]; exact hlt
  have hq2 : q < 1 + h := by rw [← hq, div_lt_iff₀ hd0]; linarith
  have ha : 0 < R.a0 * G * M := by positivity
  rw [key, hh]
  constructor
  · have : 1 < q ^ 2 := by nlinarith
    nlinarith
  · have : q ^ 2 < (1 + h) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this ha

/-- **The rotation curve of the law flattens to the Tully–Fisher value** (Sec. VI: "In the deep
regime rotation curves are flat, with `v⁴ = a₀GM_baryon`, Eq. (btfr)"; Sec. IV.C).  The field
about a mass `M` is written in `hv` as `GM/s² / (1 − e^{−√(GM/s²/a₀)})` at the radius `s`: the
right side of `Derived.galactic_law` at `g_N = GM/s²`, as a function of the radius.  The premise
ledger therefore does not list the law for this result; `tully_fisher_bound` takes the law by
name and gives the bound at every radius from which the limit follows.  For the speeds on
circular orbits in that field (`hv`, `circular_speeds`), `v(r)⁴` tends to `a₀GM` as `r` grows
without bound, so the rotation curve of the law flattens to the baryonic Tully–Fisher value.
`tully_fisher` states `v⁴ = a₀GM` for the speeds in the deep field `√(a₀g_N)` itself; this
statement takes the field of the law.  Sources: the speeds on circular orbits (`Derived`), in
the field of Eq. (law) with `g_N = GM/r²`; the conditions `G > 0`, `M > 0`. -/
theorem tully_fisher_limit (R : Reg) (G M : ℝ) (v : ℝ → ℝ) (hG : Condition.pos G)
    (hM : Condition.pos M)
    (hv : Derived.circular_speeds
      (fun s => G * M / s ^ 2 / (1 - Real.exp (-Real.sqrt (G * M / s ^ 2 / R.a0)))) v) :
    Tendsto (fun r => v r ^ 4) atTop (𝓝 (R.a0 * G * M)) := by
  have hb : ∀ r, 0 < r → R.a0 * G * M < v r ^ 4 ∧
      v r ^ 4 < R.a0 * G * M * (1 + Real.sqrt (G * M / r ^ 2 / R.a0)) ^ 2 := fun r hr =>
    tully_fisher_bound R G M r _ v hG hM hr hv rfl
  have h0 : Tendsto (fun r : ℝ => G * M / r ^ 2 / R.a0) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := G * M)).div_atTop
      (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0))).div_const R.a0
    rwa [zero_div] at this
  have h1 : Tendsto (fun r : ℝ => Real.sqrt (G * M / r ^ 2 / R.a0)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at this
  have hup : Tendsto (fun r => R.a0 * G * M * (1 + Real.sqrt (G * M / r ^ 2 / R.a0)) ^ 2) atTop
      (𝓝 (R.a0 * G * M)) := by
    have := ((h1.const_add 1).pow 2).const_mul (R.a0 * G * M)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (eventually_gt_atTop 0 |>.mono fun r hr => (hb r hr).1.le)
    (eventually_gt_atTop 0 |>.mono fun r hr => (hb r hr).2.le)

/-- **A classical share would make rotation speeds rise** (Sec. IV.C): were the carriers the
fraction `f/(1 + f)` of the body's bits, with `f = g_N/a₀` (`Condition.classical_share`, the
rejected alternative), the acceleration `g_N/b` would be `g_N + a₀`, and `v² = (g_N + a₀)r` on
circular orbits.  The acceleration `a` is a function of the radius, and the speeds on circular
orbits are those in the field `a` (`circular_speeds`); the statement speaks of the radius `r`.  The
limit far from the body is `classical_share_far`.  Sources: the speeds on circular orbits and
`a = g_N/b` (`Derived`); the conditions: `a₀ > 0`, `g_N > 0`, `r > 0` and the alternative's
premise. -/
theorem classical_share (a0 gN b r : ℝ) (a v : ℝ → ℝ) (ha0 : Condition.pos a0)
    (hgN : Condition.pos gN) (hb : Condition.classical_share b gN a0)
    (hab : Derived.share_acceleration (a r) gN b) (hv : Derived.circular_speeds a v)
    (hr : Condition.pos r) :
    a r = gN + a0 ∧ v r ^ 2 = (gN + a0) * r :=
  Law.classical_limit a0 gN (a r) b r (v r) ha0 hgN hb hab (hv r hr)

/-- **A classical share would make rotation speeds rise as `√r`** (Sec. IV.C, "A classical share":
"Then `b` would be that fraction and `a = g_N + a₀`, which tends to the constant `a₀` far from the
body, so rotation speeds would rise as `√r`").  `classical_share` gives the field `g_N + a₀` at each
radius from the rejected alternative's premise.  This result takes the speeds on circular orbits in
that field with `g_N = GM/r²` (`hv`, as `tully_fisher` takes them in the deep field).  By `hv` the
quantity `v(r)²/r` is the acceleration `GM/r² + a₀` on the orbit of radius `r`, so the first part,
that `v(r)²/r` tends to `a₀`, says that the acceleration tends to `a₀` far from the body, so that,
where `a₀ > 0`, the speeds rise as `√(a₀r)`; it uses `hv` alone.  The second part is the lower bound
`v(r)² > a₀r` at every radius `r > 0`; it uses `hv`, `G > 0` and `M > 0`.  The statement does not
say that the share is classical.  Sources: the speeds on circular orbits (`Derived`); the conditions
`G > 0`, `M > 0`. -/
theorem classical_share_far (a0 G M : ℝ) (v : ℝ → ℝ) (hG : Condition.pos G)
    (hM : Condition.pos M) (hv : Derived.circular_speeds (fun s => G * M / s ^ 2 + a0) v) :
    Tendsto (fun r => v r ^ 2 / r) atTop (𝓝 a0) ∧ ∀ r, 0 < r → a0 * r < v r ^ 2 := by
  have hG' : (0 : ℝ) < G := hG
  have hM' : (0 : ℝ) < M := hM
  have h0 : Tendsto (fun r : ℝ => G * M / r ^ 2 + a0) atTop (𝓝 (0 + a0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add tendsto_const_nhds
  rw [zero_add] at h0
  refine ⟨h0.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_), fun r hr => ?_⟩
  · show _ = v r ^ 2 / r
    rw [hv r hr]
    field_simp
  · rw [hv r hr]
    have : 0 < G * M / r ^ 2 * r := by positivity
    nlinarith

/-- **The scale goes as the square of the threshold's mean** (Sec. IV.C): with the strings'
energies spread at `μ` times the horizon's thermal energy (`Condition.threshold_mean`), so that the
threshold has the mean `μ` in place of one, the law keeps its form with the scale `μ²a₀`, so
the measured scale fixes `μ`.  The result is stated at leading order in `1/L`, as `galactic_law`
is.  Sources: Eq. (f) and `a = g_N/b` (`Derived`); the amplitude of the body's share, the amplitude
of `share_amplitude` at leading order in `1/L` (`Approx`,
`hh`); the carriers as the strings of energy at most `hℏ/(Lt_c)`, the rule of `carriers_exact`
at leading order in `1/L` (`Approx`, `hb`); the conditions: `μ > 0` and the threshold's mean. -/
theorem scale_mean (R : Reg) (gN a b h μ TN εs : ℝ) (above : ℝ → ℝ) (hμ : Condition.pos μ)
    (hME : Condition.threshold_mean R μ above) (hh : Approx.share_amplitude R h TN εs)
    (hb : Approx.carriers_leading R b h above)
    (hf : Derived.fill_fraction R gN TN εs) (hab : Derived.share_acceleration a gN b) :
    a = gN / (1 - Real.exp (-Real.sqrt (gN / (μ ^ 2 * R.a0)))) := by
  -- the threshold's survival function, `e^{−x/μ}` with the spread of `hME`
  have hθ : 0 < R.ℏ / (R.L * R.tc) := by
    reg_facts R
    have htc : 0 < R.tc := by unfold Reg.tc; positivity
    positivity
  have hμ' : 0 < μ := hμ
  have hsurv : ∀ x, 0 ≤ x →
      (fun y => above (y * (R.ℏ / (R.L * R.tc)))) x = Real.exp (-x / μ) := by
    intro x hx
    show above (x * (R.ℏ / (R.L * R.tc))) = Real.exp (-x / μ)
    rw [hME _ (mul_nonneg hx hθ.le), ← neg_mul, mul_div_mul_right _ _ hθ.ne']
  have hb' : b = 1 - (fun y => above (y * (R.ℏ / (R.L * R.tc)))) (Real.sqrt (gN / R.a0)) := by
    have h0 : h = Real.sqrt (2 * R.kB * TN * R.ln2 / R.matter εs) := hh
    have h1 : b = 1 - above (h * (R.ℏ / (R.L * R.tc))) := hb
    have h2 : 2 * R.kB * TN * R.ln2 / R.matter εs = gN / R.a0 := hf
    rw [h0, h2] at h1
    exact h1
  exact R.law_scale_mean gN a b μ hμ' _ hsurv hb' hab

/-- **The scale at every epoch, and `Λ` from it** (Secs. V and VI): with Jacobson's `G` and the
constant `Λ = 3/R_Λ²`, `a₀ = (1 − ln 2)√π/((ln 2)^{3/2}L) · √(c⁷/ℏG)`, a fixed fraction of the Planck
acceleration, and `Λ = 12πc³/(L²ℏG ln 2)`; the same formula with another `G'` gives twice the scale
only if `G' = G/4`; **only the product `Lℓ_c` enters `a₀`**, `a₀ = (1 − ln 2)πc²/(ln 2 · Lℓ_c)`
(Sec. IV.C, after Eq. (f)); and **`Λ` from `a₀`**, `R_Λ = (1 − ln 2)c²/(2 ln 2 a₀)` and
`Λ = 12(ln 2)²a₀²/((1 − ln 2)²c⁴)`.  The product form of `a₀` and `R_Λ` from `a₀` restate the
definition of `a₀` and take no premise.  Sources: `G` and the constant (`Derived`). -/
theorem scale (R : Reg) (G Λ : ℝ) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) :
    (R.a0 = (1 - R.ln2) * Real.sqrt R.pi / (R.ln2 * Real.sqrt R.ln2 * R.L) *
        Real.sqrt (R.c ^ 7 / (R.ℏ * G)) ∧
      Λ = 12 * R.pi * R.c ^ 3 / (R.L ^ 2 * R.ℏ * G * R.ln2) ∧
      ∀ G' : ℝ, 0 < G' →
        (1 - R.ln2) * Real.sqrt R.pi / (R.ln2 * Real.sqrt R.ln2 * R.L) *
          Real.sqrt (R.c ^ 7 / (R.ℏ * G')) = 2 * R.a0 → G' = G / 4) ∧
    R.a0 = (1 - R.ln2) * R.pi * R.c ^ 2 / (R.ln2 * (R.L * R.ℓc)) ∧
    R.RL = (1 - R.ln2) * R.c ^ 2 / (2 * R.ln2 * R.a0) ∧
    Λ = 12 * R.ln2 ^ 2 * R.a0 ^ 2 / ((1 - R.ln2) ^ 2 * R.c ^ 4) :=
  ⟨R.scale_over_time G Λ hJ ((R.deSitter G Λ).1 hdS), R.a0_depends_on_product,
    (R.Lambda_from_a0 G Λ hdS).1, (R.Lambda_from_a0 G Λ hdS).2⟩

/-! ### Sec. IV.D: the push, the zero-gravity radius, the expansion -/

/-- **Eq. (push)** (Sec. IV.D): with the constant of the solution without a mass, the field about a
mass is `g = GM/r² − c²r/R_Λ²`, the pull less the push, in cells
`a/a_c = α/(πn² ln 2) − 4π²n/L²`.  Sources: `G` and the constant (`Derived`); the condition
`r > 0`. -/
theorem push (R : Reg) (G M Λ r : ℝ) (hr : Condition.pos r) (hJ : Derived.jacobson_G R G)
    (hdS : Derived.deSitter_horizon R G Λ) :
    R.gSdS G M Λ r = G * M / r ^ 2 - R.c ^ 2 * r / R.RL ^ 2 ∧
    R.gSdS G M Λ r / R.ac = R.α M / (R.pi * R.n r ^ 2 * R.ln2) - 4 * R.pi ^ 2 * R.n r / R.L ^ 2 :=
  R.push G M Λ r hr hJ hdS

/-- **The zero-gravity radius** (Sec. IV.D): where the field vanishes, `r_z³ = GMR_Λ²/c²`, pull and
push each `c²r_z/R_Λ²`, which is below the scale `a₀` exactly when `r_z < (1 − ln 2)R_Λ/(2 ln 2)`,
so that the pull that meets the push is in the deep regime (`pull_at_balance`,
`pull_beyond_balance`).  The last part compares the push with
the definition of `a₀` and takes no premise.  Sources: the constant `Λ = 3/R_Λ²` (`Derived`); the
conditions: `r_z > 0` and the field zero there. -/
theorem zero_gravity (R : Reg) (G M Λ rz : ℝ) (hrz : Condition.pos rz)
    (hdS : Derived.deSitter_horizon R G Λ) (hz : Condition.zero_field R G M Λ rz) :
    rz ^ 3 = G * M * R.RL ^ 2 / R.c ^ 2 ∧ G * M / rz ^ 2 = R.c ^ 2 * rz / R.RL ^ 2 ∧
    (R.c ^ 2 * rz / R.RL ^ 2 < R.a0 ↔ rz < (1 - R.ln2) * R.RL / (2 * R.ln2)) :=
  R.zero_gravity G M Λ rz hrz hdS hz

/-- **The limit up to which the solution with a mass has a horizon, as a fraction of `R_Λ`** (Sec.
IV.D: "Even counted as one, it would lie beyond the limit up to which the solution has a horizon at
all (Appendix A)").  With the constant of the solution without a mass, `Λ = 3/R_Λ²`
(`deSitter_horizon`), the solution with a mass `M` has a horizon, a radius `r > 0` at which
`f(r) = 1 − 2GM/c²r − Λr²/3` vanishes, if and only if `GM/c²R_Λ ≤ 1/3√3` (`Reg.horizon_limit` where
`GM > 0`; where `GM ≤ 0` both sides hold).  `Λ > 0` comes from `deSitter_horizon`, with `R_Λ > 0` a
property of every register.  The figure `GM/c²R_Λ = 0.23 > 1/3√3` for the matter of the universe is
`Numerics.cosmic_mass_beyond_nariai`; the statement does not compute it, and
`Numerics.cosmic_mass_no_horizon` joins that figure with `Reg.horizon_limit`.  Sources: the constant
of the solution (`Derived`). -/
theorem horizon_limit_ratio (R : Reg) (G M Λ : ℝ) (hdS : Derived.deSitter_horizon R G Λ) :
    (∃ r, 0 < r ∧ R.fSdS G M Λ r = 0) ↔
      G * M / (R.c ^ 2 * R.RL) ≤ 1 / (3 * Real.sqrt 3) := by
  reg_facts R
  have hRL := R.RL_pos
  have hΛ : Λ = 3 / R.RL ^ 2 := (R.deSitter G Λ).1 hdS
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hf : ∀ r, R.fSdS G M Λ r = R.fSdS (G * M) 1 Λ r := by
    intro r; unfold Reg.fSdS; ring
  rcases le_or_gt (G * M) 0 with hm | hm
  · -- `GM ≤ 0`: the right side holds, and `f` changes sign on `[R_Λ, 2R_Λ + |GM|/c²]`
    have hr : G * M / (R.c ^ 2 * R.RL) ≤ 1 / (3 * Real.sqrt 3) :=
      le_trans (div_nonpos_of_nonpos_of_nonneg hm (by positivity)) (by positivity)
    refine ⟨fun _ => hr, fun _ => ?_⟩
    set m := G * M / R.c ^ 2 with hmdef
    have hm0 : m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hm (by positivity)
    set r₁ := 2 * R.RL - m with hr₁
    have hR1 : R.RL ≤ r₁ := by rw [hr₁]; linarith
    have hfx : ∀ r, 0 < r → R.fSdS G M Λ r = 1 - 2 * m / r - r ^ 2 / R.RL ^ 2 := by
      intro r hr0
      unfold Reg.fSdS
      rw [hΛ, hmdef]
      field_simp
    have hcont : ContinuousOn (R.fSdS G M Λ) (Set.Icc R.RL r₁) := fun x hx =>
      (R.hasDerivAt_fSdS G M Λ x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hfa : 0 ≤ R.fSdS G M Λ R.RL := by
      rw [hfx _ hRL]
      have e : R.RL ^ 2 / R.RL ^ 2 = 1 := div_self (by positivity)
      rw [e]
      have : 2 * m / R.RL ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRL.le
      linarith
    have hr₁0 : 0 < r₁ := by linarith
    have hfb : R.fSdS G M Λ r₁ ≤ 0 := by
      rw [hfx _ hr₁0]
      have h4 : 4 ≤ r₁ ^ 2 / R.RL ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : -2 * m / r₁ ≤ 2 := by
        rw [div_le_iff₀ hr₁0]
        nlinarith
      have : 2 * m / r₁ = -(-2 * m / r₁) := by ring
      linarith
    obtain ⟨r, hrI, hr0⟩ := intermediate_value_Icc' hR1 hcont ⟨hfb, hfa⟩
    exact ⟨r, by linarith [hrI.1], hr0⟩
  · -- `GM > 0`: `Reg.horizon_limit`, with `9Λ(GM/c²)² = 27(GM/c²R_Λ)²`
    have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
    have key := R.horizon_limit (G * M) 1 Λ hm one_pos hΛ0
    simp only [← hf, mul_one] at key
    rw [key]
    have hx : 0 ≤ G * M / (R.c ^ 2 * R.RL) := by positivity
    have e : 9 * Λ * (G * M / R.c ^ 2) ^ 2 = 27 * (G * M / (R.c ^ 2 * R.RL)) ^ 2 := by
      rw [hΛ]; field_simp; ring
    have e2 : (1 / (3 * Real.sqrt 3)) ^ 2 = 1 / 27 := by
      rw [div_pow, mul_pow, hs3]; norm_num
    rw [e, ← sq_le_sq₀ hx (by positivity), e2]
    constructor <;> intro h <;> linarith

/-- **At the zero-gravity radius the pull is that of Eq. (deep)** (Sec. IV.D: "That acceleration
is below `a₀` whenever `r_z < (1 − ln 2)R_Λ/2 ln 2 = 0.22R_Λ`, and far below it for any galaxy,
group, or cluster, so the pull that meets the push is that of Eq. (deep)").  It takes the
hypotheses of `zero_gravity`, `h = √((c²r_z/R_Λ²)/a₀) ≤ 1/2` at `r_z` (`hh`), where
`Numerics.zero_gravity_deep` certifies `c²r_z/R_Λ² < a₀/40` for every mass up to `10¹⁶ M☉`, and
the law, Eq. (law), at `r_z` (`hlaw`).  With `g_N = GM/r_z²`, Newton's pull equals the push
`c²r_z/R_Λ²` there (`zero_gravity`).  The first part: `h = √(g_N/a₀) ≤ 1/2` at `r_z`.  It is
`hh` carried to `g_N` by the balance of `zero_gravity`.  The second part: the acceleration `a`
of the law lies within `a₀h³` of `√(a₀g_N) + g_N/2`, Eq. (deep).  It is `deep_limit` at this
`g_N`, which takes `h ≤ 1/2` from the first part.  Beyond `r_z` the same holds
(`pull_beyond_balance`).  The statement does not say that `h ≤ 1/2` holds for a given body, which is
`Numerics.zero_gravity_deep`, nor where the pull of Eq. (law) meets the push, which `pull_and_push`
places beyond `r_z`.  Sources: the constant `Λ = 3/R_Λ²` and the law at `r_z` (`Derived`); the
conditions: `r_z > 0`, the field zero there, `h ≤ 1/2` there. -/
theorem pull_at_balance (R : Reg) (G M Λ rz a : ℝ) (hrz : Condition.pos rz)
    (hdS : Derived.deSitter_horizon R G Λ) (hz : Condition.zero_field R G M Λ rz)
    (hh : Condition.at_most_half (Real.sqrt (R.c ^ 2 * rz / R.RL ^ 2 / R.a0)))
    (hlaw : Derived.galactic_law R a (G * M / rz ^ 2)) :
    Real.sqrt (G * M / rz ^ 2 / R.a0) ≤ 1 / 2 ∧
    Real.sqrt (R.a0 * (G * M / rz ^ 2)) + G * M / rz ^ 2 / 2
        - R.a0 * Real.sqrt (G * M / rz ^ 2 / R.a0) ^ 3 ≤ a ∧
    a ≤ Real.sqrt (R.a0 * (G * M / rz ^ 2)) + G * M / rz ^ 2 / 2
        + R.a0 * Real.sqrt (G * M / rz ^ 2 / R.a0) ^ 3 := by
  reg_facts R
  have hrz' : (0 : ℝ) < rz := hrz
  have hRL := R.RL_pos
  obtain ⟨-, hbal, -⟩ := zero_gravity R G M Λ rz hrz hdS hz
  have hgz : 0 < G * M / rz ^ 2 := by rw [hbal]; positivity
  have hh' : Real.sqrt (G * M / rz ^ 2 / R.a0) ≤ 1 / 2 := by rw [hbal]; exact hh
  exact ⟨hh', deep_limit R a _ hgz hh' hlaw⟩

/-- **Beyond the zero-gravity radius the pull is that of Eq. (deep)** (Sec. IV.D: "That
acceleration is below `a₀` whenever `r_z < (1 − ln 2)R_Λ/2 ln 2 = 0.22R_Λ`, and far below it for
any galaxy, group, or cluster, so the pull that meets the push is that of Eq. (deep)").  It takes
the hypotheses of `zero_gravity` at `r_z`, `h ≤ 1/2` at `r_z` (`hh`), as `pull_at_balance` takes
them, a radius `r > r_z` (`hr`, which gives `r_z > 0`), and the law, Eq. (law), at `r` (`hlaw`).
Newton's pull `g_N = GM/r²` at `r` is below the pull at `r_z`, which equals the push there
(`zero_gravity`).  The first part: `h = √(g_N/a₀) ≤ 1/2` at `r`.  It is `hh` carried to
`g_N = GM/r²`, which is smaller at `r > r_z`.  The second part: the acceleration `a` of the law at
`r` lies within `a₀h³` of `√(a₀g_N) + g_N/2`, Eq. (deep).  It is `deep_limit` at this `g_N`, which
takes `h ≤ 1/2` from the first part.  So the pull that meets the push, which `pull_and_push` places
beyond `r_z`, is that of Eq. (deep).  The statement does not say that `h ≤ 1/2` holds for a given
body, which is `Numerics.zero_gravity_deep`.  Sources: the constant `Λ = 3/R_Λ²` and the law at `r`
(`Derived`); the conditions: `r` beyond `r_z > 0`, the field zero at `r_z`, `h ≤ 1/2` there. -/
theorem pull_beyond_balance (R : Reg) (G M Λ rz r a : ℝ) (hr : Condition.between rz 0 r)
    (hdS : Derived.deSitter_horizon R G Λ) (hz : Condition.zero_field R G M Λ rz)
    (hh : Condition.at_most_half (Real.sqrt (R.c ^ 2 * rz / R.RL ^ 2 / R.a0)))
    (hlaw : Derived.galactic_law R a (G * M / r ^ 2)) :
    Real.sqrt (G * M / r ^ 2 / R.a0) ≤ 1 / 2 ∧
    Real.sqrt (R.a0 * (G * M / r ^ 2)) + G * M / r ^ 2 / 2
        - R.a0 * Real.sqrt (G * M / r ^ 2 / R.a0) ^ 3 ≤ a ∧
    a ≤ Real.sqrt (R.a0 * (G * M / r ^ 2)) + G * M / r ^ 2 / 2
        + R.a0 * Real.sqrt (G * M / r ^ 2 / R.a0) ^ 3 := by
  reg_facts R
  obtain ⟨hrz', hlt⟩ := hr
  have hRL := R.RL_pos
  have ha0 := R.a0_pos
  obtain ⟨-, hbal, -⟩ := zero_gravity R G M Λ rz hrz' hdS hz
  have hgz : 0 < G * M / rz ^ 2 := by rw [hbal]; positivity
  have hGM : 0 < G * M := by
    have := mul_pos hgz (pow_pos hrz' 2)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hrz'.ne')] at this
  have hh' : Real.sqrt (G * M / rz ^ 2 / R.a0) ≤ 1 / 2 := by rw [hbal]; exact hh
  have hr0 : 0 < r := lt_trans hrz' hlt
  have hgr : 0 < G * M / r ^ 2 := by positivity
  have hle : G * M / r ^ 2 ≤ G * M / rz ^ 2 :=
    div_le_div_of_nonneg_left hGM.le (by positivity) (pow_le_pow_left₀ hrz'.le hlt.le 2)
  have hhr : Real.sqrt (G * M / r ^ 2 / R.a0) ≤ 1 / 2 :=
    le_trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle ha0.le)) hh'
  exact ⟨hhr, deep_limit R a _ hgr hhr hlaw⟩

/-- **De Sitter expansion at `H_∞ = c/R_Λ`, `2π` over the lap time** (Sec. IV.D, Eq. (clock)): in
the solution without a mass the field at the distance `r` is the push alone, `g = −H_∞²r`, with
`H_∞ = c/R_Λ` and with `H_∞ = 2π/(Lt_c)`, `2π` over the lap time of a largest ring.  The paper
reads the field as the acceleration with which a free body at that distance recedes, as in an
expansion at the rate `H_∞`.  The statement gives only the field.  Sources: the constant of the
solution without a mass (`Derived`); the condition `r > 0`. -/
theorem hubble (R : Reg) (G Λ r : ℝ) (hr : Condition.pos r)
    (hdS : Derived.deSitter_horizon R G Λ) :
    R.gSdS G 0 Λ r = -((R.c / R.RL) ^ 2 * r) ∧
      R.gSdS G 0 Λ r = -((2 * R.pi / (R.L * R.tc)) ^ 2 * r) := by
  have hr' : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
  have h1 : R.gSdS G 0 Λ r = -((R.c / R.RL) ^ 2 * r) := by
    rw [R.gSdS_eq G 0 Λ r hr', (R.deSitter G Λ).1 hdS]
    ring
  exact ⟨h1, by rw [← R.hubble]; exact h1⟩

/-- **The drift of `G` with a Hubble-radius horizon** (Sec. IV.D): Eqs. (ident) and (G) tie the
cell to the horizon's radius and `G` to the square of that radius,
`G = 4πc³R_Λ²/(ℏL² ln 2)` (`Reg.G_eq`).  Were
the horizon the Hubble radius `c/H` at every time (`hH`, the rejected alternative's premise), with
`L` fixed (Postulate 1) and `c` and `ℏ` those of the units, `G ∝ R_H²` would drift at
`Ġ/G = 2H(1 + q)`, with `H = ȧ/a` and `q = −äa/ȧ²`.  Sources: `L` constant (Postulate 1); the
units; `G` from Jacobson's step with the count at every time (`Derived`), which supposes the
premises of `jacobson_G` at every time, as the line `rests on:` of the premise ledger names them;
the conditions: the scale factor with its rates, and the alternative's premise. -/
theorem G_drift (Rt : ℝ → Reg) (G : ℝ → ℝ) (hL : P1.constant_L Rt)
    (hconst : Units.si_constants Rt) (hJ : Derived.jacobson_G_in_time Rt G) (a adot : ℝ → ℝ)
    (addot t : ℝ) (hq : Condition.deceleration a adot addot t)
    (hH : Condition.hubble_horizon Rt a adot) :
    HasDerivAt G (2 * (adot t / a t) * (1 + -(addot * a t / adot t ^ 2)) * G t) t := by
  have hG : G = fun s => (Rt 0).GHubble (adot s / a s) := by
    funext s
    obtain ⟨hc, hℏ, -⟩ := hconst s
    have hpi : (Rt s).pi = (Rt 0).pi := rfl
    have hln2 : (Rt s).ln2 = (Rt 0).ln2 := rfl
    unfold Reg.GHubble
    rw [((Rt s).G_eq (G s) (hJ s)).2, hH s, hc, hℏ, hL s, hpi, hln2]
  rw [hG]
  exact (Rt 0).G_drift a adot addot t hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

/-! ### Secs. IV.D and VI: constancy in time; then the first law of the horizon with `Λ` free
(Sec. IV.D) and a block's fraction as a probability (Sec. IV.A) -/

/-- **`G`, `Λ`, `GΛ` and `a₀` are constant in time** (Sec. IV.D, Eq. (Lambda)): with `L` and the
cell constant, in the SI units, `G = c³ℓ_c²/πℏ ln 2` and `Λ = 3/R_Λ²` are the same at every time,
and `GΛ = 12πc³/ℏL² ln 2` is fixed by `L` alone.  So is `a₀ = (1 − ln 2)c²/(2 ln 2 R_Λ)`, with
the radius constant ("`G`, `a₀`, and `Λ` are all constant").  With `L` fixed, `G` is constant
exactly when the radius is (`G_constant_iff`).  Sources: `L` and the cell constant (Postulate 1);
the units; `G` and the constant of the solution at every time (`Derived`), which
suppose the premises of `jacobson_G` and of `deSitter_horizon` at every time, as the line
`rests on:` of the premise ledger names them. -/
theorem constants_in_time (Rt : ℝ → Reg) (G Λ : ℝ → ℝ) (hL : P1.constant_L Rt)
    (hℓc : P1.constant_cell Rt) (hconst : Units.si_constants Rt)
    (hdS : Derived.deSitter_horizon_in_time Rt G Λ) (hJ : Derived.jacobson_G_in_time Rt G) :
    (∀ s, G s = G 0) ∧ (∀ s, Λ s = Λ 0) ∧
    (∀ s, G s * Λ s = 12 * (Rt 0).pi * (Rt 0).c ^ 3 / ((Rt 0).ℏ * (Rt 0).L ^ 2 * (Rt 0).ln2)) ∧
    ∀ s, (Rt s).a0 = (Rt 0).a0 := by
  refine ⟨Reg.G_constant Rt G hconst hℓc hJ, Reg.Lambda_constant Rt G Λ hL hℓc hdS,
    Reg.GLambda_constant Rt G Λ hL hconst hdS hJ, fun s => ?_⟩
  have hconst' : ∀ s, (Rt s).c = (Rt 0).c ∧ (Rt s).ℏ = (Rt 0).ℏ ∧ (Rt s).kB = (Rt 0).kB := hconst
  have hc := (hconst' s).1
  have hR : (Rt s).RL = (Rt 0).RL := Reg.horizon_constant Rt hL hℓc s
  have hln2 : (Rt s).ln2 = (Rt 0).ln2 := rfl
  unfold Reg.a0
  rw [hc, hR, hln2]

/-- **`G` is constant exactly when the horizon's radius is** (Sec. III.C: "with `L` a constant of
nature and one bit per ring, `G` is constant exactly when the horizon radius is").  Jacobson's step
with the count gives `G = 4πc³R_Λ²/(ℏL² ln 2)` at every time (Eq. (G), `Reg.G_eq`), the bit per ring
entering through the entropy density of the count.  With `L` fixed (Postulate 1) and `c` and `ℏ`
those of the units, `G` is the same at every time if and only if the horizon's radius `R_Λ` is.  The
statement does not say that either is constant: `constants_in_time` derives from the constant cell
that `G` is constant, and from the constant `L` and cell that `Λ` and `a₀` are.  Sources: `L`
constant (Postulate 1); the units; `G` from Jacobson's step with the count at every time
(`Derived`), which supposes the premises of `jacobson_G` at every time, as the line `rests on:` of
the premise ledger names them. -/
theorem G_constant_iff (Rt : ℝ → Reg) (G : ℝ → ℝ) (hL : P1.constant_L Rt)
    (hconst : Units.si_constants Rt) (hJ : Derived.jacobson_G_in_time Rt G) :
    (∀ s, G s = G 0) ↔ ∀ s, (Rt s).RL = (Rt 0).RL := by
  have hK : 0 < 4 * (Rt 0).pi * (Rt 0).c ^ 3 / ((Rt 0).ℏ * (Rt 0).L ^ 2 * (Rt 0).ln2) := by
    reg_facts (Rt 0)
    positivity
  have key : ∀ s, G s = 4 * (Rt 0).pi * (Rt 0).c ^ 3 / ((Rt 0).ℏ * (Rt 0).L ^ 2 * (Rt 0).ln2) *
      (Rt s).RL ^ 2 := by
    intro s
    obtain ⟨hc, hℏ, -⟩ := hconst s
    have hpi : (Rt s).pi = (Rt 0).pi := rfl
    have hln2 : (Rt s).ln2 = (Rt 0).ln2 := rfl
    rw [((Rt s).G_eq (G s) (hJ s)).2, hc, hℏ, hL s, hpi, hln2]
    ring
  constructor
  · intro h s
    have h2 : (Rt s).RL ^ 2 = (Rt 0).RL ^ 2 := by
      have e := h s
      rw [key s, key 0] at e
      exact mul_left_cancel₀ hK.ne' e
    exact (pow_left_inj₀ (Rt s).RL_pos.le (Rt 0).RL_pos.le two_ne_zero).1 h2
  · intro h s
    rw [key s, key 0, h s]

/-- **`Λ̇/Λ = −Ġ/G`** (Sec. VI): with `GΛ` constant, the rates of change of `G` and `Λ` are
opposite, so the lunar bound on `Ġ/G` bounds `Λ̇/Λ`; the drift of the density
`ρ_Λ = Λc⁴/8πG`, `2Λ̇/Λ`, is `density_rate`.  Sources: `L` constant (Postulate 1); the units;
`G` and the constant of the solution at every time (`Derived`), which suppose the premises of
`jacobson_G` and of `deSitter_horizon` at every time, as the line `rests on:` of the premise
ledger names them; the condition: `G` and `Λ` have the rates `G′` and `Λ′` at `t`
(`Condition.rates_at`, whose clauses `G t ≠ 0` and `Λ t ≠ 0` follow from the derived statements;
the condition bundles them with the rates, and they are not needed). -/
theorem lambda_rate (Rt : ℝ → Reg) (G Λ : ℝ → ℝ) (hL : P1.constant_L Rt)
    (hconst : Units.si_constants Rt) (hdS : Derived.deSitter_horizon_in_time Rt G Λ)
    (hJ : Derived.jacobson_G_in_time Rt G) (G' Λ' t : ℝ)
    (hrates : Condition.rates_at G Λ G' Λ' t) : Λ' / Λ t = -(G' / G t) :=
  Reg.Lambda_rate_in_time Rt G Λ hL hconst hdS hJ G' Λ' t hrates.1 hrates.2.1 hrates.2.2.1
    hrates.2.2.2

/-- **The drift of the vacuum's density** (Appendix A: "Referred to the density `ρ_Λ = Λc⁴/8πG`,
whose drift is `Λ̇/Λ − Ġ/G = 2Λ̇/Λ`, the figure doubles").  The density `ρ_Λ` of the register at the
time `s` is `Λc⁴/8πG` then (`vacuum_density`), with `c` that of the units.  Where `G` and `Λ` have
the rates `G′` and `Λ′` at `t`, the first part: `ρ_Λ` has the derivative `ρ_Λ(t)(Λ′/Λ − G′/G)` at
`t`, so its rate over its value is `Λ′/Λ − G′/G`.  The second: with `Λ′/Λ = −G′/G` (`lambda_rate`)
that rate is `2Λ′/Λ`.  The statement does not give the figure `9.7×10⁻⁴`, nor any bound on the
rates.  Sources: `L` constant (Postulate 1); the units; `G` and the constant of the solution at
every time (`Derived`), which suppose the premises of `jacobson_G` and of `deSitter_horizon` at
every time, as the line `rests on:` of the premise ledger names them; the condition: `G` and `Λ`
have the rates `G′` and `Λ′` at `t` (`Condition.rates_at`, whose clauses `G t ≠ 0` and `Λ t ≠ 0`
follow from the derived statements; the condition bundles them with the rates, and they are not
needed). -/
theorem density_rate (Rt : ℝ → Reg) (G Λ : ℝ → ℝ) (hL : P1.constant_L Rt)
    (hconst : Units.si_constants Rt) (hdS : Derived.deSitter_horizon_in_time Rt G Λ)
    (hJ : Derived.jacobson_G_in_time Rt G) (G' Λ' t : ℝ)
    (hrates : Condition.rates_at G Λ G' Λ' t) :
    HasDerivAt (fun s => (Rt s).ρΛ) ((Rt t).ρΛ * (Λ' / Λ t - G' / G t)) t ∧
    Λ' / Λ t - G' / G t = 2 * (Λ' / Λ t) := by
  obtain ⟨hG, hΛ, hG0, hΛ0⟩ := hrates
  have hrate := lambda_rate Rt G Λ hL hconst hdS hJ G' Λ' t ⟨hG, hΛ, hG0, hΛ0⟩
  reg_facts (Rt 0)
  have hρ : (fun s => (Rt s).ρΛ) = fun s => Λ s * (Rt 0).c ^ 4 / (8 * (Rt 0).pi * G s) := by
    funext s
    obtain ⟨hc, -, -⟩ := hconst s
    have hpi : (Rt s).pi = (Rt 0).pi := rfl
    rw [((Rt s).ρΛ_eq (G s) (Λ s) (hJ s) (hdS s)).2, hc, hpi]
  have hne : 8 * (Rt 0).pi * G t ≠ 0 := by positivity
  have hd := (hΛ.mul_const ((Rt 0).c ^ 4)).div (hG.const_mul (8 * (Rt 0).pi)) hne
  refine ⟨?_, ?_⟩
  · rw [hρ, congrFun hρ t]
    convert hd using 1
    field_simp
  · have e : G' / G t = -(Λ' / Λ t) := by rw [hrate]; ring
    rw [e]; ring

/-- **The bound on the equation of state** (Sec. VI): a component whose density's rate of change
is bounded by `b` has `|1 + w| ≤ b/3H`, since `ρ̇/ρ = −3H(1 + w)` by its first law.  Sources: the
first law for a component (thermodynamics); the conditions: the component in the expanding scale
factor, and the bound. -/
theorem w_bound (ρ a : ℝ → ℝ) (ρdot adot w b t : ℝ) (hc : Condition.component ρ a ρdot adot t)
    (first_law : Thermo.first_law_component ρ a w t) (hb : Condition.drift_bound ρ ρdot t b) :
    |1 + w| ≤ b / (3 * (adot / a t)) :=
  Reg.w_bound ρ a ρdot adot w b t hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 first_law hb

/-- **The first law of the cosmological horizon with `Λ` free, and the Clausius relation exactly
when `Λ` does not change** (Sec. IV.D): along the family of bodies at rest whose mass grows, with
the horizon thermal at its period, `d(Mc²) = −T dS + V dP` with `S = η₀·4πr²`, `V = 4πr³/3` and
`P = −Λc⁴/8πG`; so `d(Mc²) = −T dS`, the Clausius relation, holds exactly when `dΛ = 0`.  Sources:
the horizon thermal (thermodynamics); Jacobson's `G` for the density (`Derived`); the conditions:
the family, `s` inside it, `η₀ > 0`. -/
theorem first_law_extended (R : Reg) (G η₀ : ℝ) (M Λ r T : ℝ → ℝ) (s₁ : ℝ)
    (hη₀ : Condition.pos η₀) (hJ : Derived.jacobson_G_density R G η₀)
    (hfam : Condition.body_family R G M Λ r s₁)
    (I1 : Thermo.horizon_thermal_family R G M Λ r T s₁) (s : ℝ)
    (hs : Condition.inside_family s s₁) :
    deriv (fun t => M t * R.c ^ 2) s = -(T s) * deriv (fun t => η₀ * (4 * R.pi * r t ^ 2)) s
        + 4 * R.pi * r s ^ 3 / 3 * deriv (fun t => -(Λ t) * R.c ^ 4 / (8 * R.pi * G)) s ∧
    (deriv (fun t => M t * R.c ^ 2) s = -(T s) * deriv (fun t => η₀ * (4 * R.pi * r t ^ 2)) s ↔
      deriv Λ s = 0) := by
  obtain ⟨-, -, hfam'⟩ := hfam
  obtain ⟨hM, hΛ, hr, hpos, -, hg⟩ := hfam' s hs
  have hhor : ∀ᶠ t in nhds s, R.fSdS G (M t) (Λ t) (r t) = 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact (hfam' t ht).2.2.2.2.1
  exact ⟨R.first_law_extended G η₀ hη₀ hJ hM hΛ hr hpos hg hhor (I1 s hs),
    R.clausius_iff G η₀ hη₀ hJ hM hΛ hr hpos hg hhor (I1 s hs)⟩

/-- **A block's fraction is a conditional probability** (Sec. IV.A: "The fraction of 1s on a block
is the probability of the outcome 1 given the block's joint outcome").  With each cell's bit one
possible outcome of the qubit's measurement, the bits alike (`halike`), the probability that the
outcome is `1`, given that it is the bit of a cell of the block `B` (`Capacity.condProb`), is the
fraction of 1s on `B`.  The ceilings and `one_cell_block` do not take the equal weights: they take
only that a joint outcome that occurs is the outcome at a position
(`P1.outcomes_at_positions`).  Sources: Postulate 1's bits as the possible outcomes, alike, on
the ring of one string. -/
theorem block_fraction {Cell : Type*} [Fintype Cell] (read : Cell → ℝ)
    (halike : P1.ring_bits_alike read) (b : Cell → Bool) (B : Finset Cell) :
    Capacity.condProb read b B = Capacity.frac b B :=
  Capacity.block_fraction_read read halike b B

/-! ### Sec. IV.E: the thermal distribution of a free string -/

/-- **The Gibbs distribution has the most entropy** (Sec. IV.E; the Data availability): of all
distributions on a finite set with the mean energy of the Gibbs distribution at `β`, the Gibbs
distribution has the most entropy (Sec. IV.E: "Thermodynamics gives a system the distribution of
most entropy at its mean energy, the Gibbs distribution."); and **a free string's is `1/2, 1/2`**
(Sec. IV.E: "Over a free string's two configurations, its senses, which have one energy, it is
`1/2`, `1/2` at every temperature: one bit, whatever energy the string holds."): the energy of a
sense is the energy of the factor of its tick, and the two ticks are one map by Postulate 2's
clause on directions, so the two energies are one (`Qubit.Tick.energy_eq`), and the Gibbs
distribution on them is `1/2, 1/2` at every temperature.  The first part is Gibbs' inequality
under the conditions, mathematics that takes no premise, and the second part takes the tick.  A
set that a distribution weights is not empty, since the weights sum to one, so the proof builds
that instance from `hP`.  Sources: the tick of a free string, of which the proof takes the field
`hdir` alone, Postulate 2's clause on directions (the structure `Tick`); the conditions: `P` a
distribution with that mean energy. -/
theorem gibbs {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (β : ℝ) (P : Ω → ℝ)
    (hP : Condition.distribution P) (hmean : Condition.same_mean E β P)
    (T : Qubit.Tick L) (En : ℂ → ℝ) (β' : ℝ) :
    Entropy.shannon P ≤ Entropy.shannon (Entropy.gibbs E β) ∧
    ∀ b, Entropy.gibbs (T.energy En) β' b = 1 / 2 := by
  have : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.2
    simp at this
  exact ⟨Entropy.shannon_le_shannon_gibbs E β P hP.1 hP.2 hmean,
    fun b => Entropy.gibbs_two_equal (T.energy En) β' (T.energy_eq En) b⟩

/-! ### Sec. II: the count of a sphere's strings, their entropy and the observer's own rings -/

open scoped Quaternion in
/-- **The strings a sphere holds, Eq. (N)** (Sec. II): in the solution without a mass, whose
constant is `Λ = 3/R_Λ²` (`hdS`, derived in Sec. IV.D), with every largest ring a closed spacelike
geodesic of length `Lℓ_c` of its space at an instant, the three-sphere of radius `R_Λ`, the rings
draw as great circles of the three-sphere, and the sphere of the drawing about any point, at the
distance `s` with the areal radius `r`, holds on average over the rotations of the drawing, with
any weighting that prefers no rotation, `N_s(r)(1 − 2/L + 4/L²)` strings, `N_s(r) = (L²/4)(r/R_Λ)²`.
The first two parts, `Λ > 0` and `Λ = 3/R_Λ²`, are the derived statement `hdS` restated: they rest
on the derivation of Sec. IV.D (`deSitter_horizon`), not on Postulate 2's sentence alone.  With
`R.L = L` the rings as geodesics give the same constant (`Bridge.sphere_strings_deSitter`), so the
premises agree.  Sources: the constant of the solution without a mass (`Derived`,
`deSitter_horizon`); Postulate 2's last sentence with Sec. II's largest ring, read in that solution
(the rings as geodesics); Postulate 1's first sentence applied to the count (no rotation of the
drawing preferred); Postulate 2's fourth clause, which gives `4 ≤ L`; the conditions `R.L = L`
and the sphere of the drawing.  It takes the register, the structure `Horizon`, which carries
Postulate 2's clauses on incidence. -/
theorem sphere_strings (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (ν : MeasureTheory.Measure (Metric.sphere (0 : ℍ) 1)) (hν : P1.no_rotation_preferred ν)
    {Λ : ℝ} (G : ℝ) (hdS : Derived.deSitter_horizon R G Λ) (γ : H.Loop → Geodesic.Curve ℝ ℍ)
    (hrings : P2.rings_geodesics H R Λ γ)
    {s r : ℝ} (hsph : Condition.drawn_sphere R s r) (ξ₀ : {q : ℍ // q ∈ Metric.sphere (0 : ℍ) 1}) :
    0 < Λ ∧ Λ = 3 / R.RL ^ 2 ∧
    ∃ D : Crossing.Drawing H.Loop ℍ R.RL,
      (∀ l, Crossing.greatCircle (D.a l) (D.b l) = Set.range (fun t => ((γ l).pos t).2)) ∧
      ∫ q, ((D.rotate (Center.leftRot q)).strings (R.RL • (ξ₀ : ℍ)) s : ℝ) ∂ν
        = R.Ns r * (1 - 2 / R.L + 4 / R.L ^ 2) := by
  have := hν.1
  have := hν.invariant
  -- the constant is the derived one of the solution without a mass
  have hΛeq : Λ = 3 / R.RL ^ 2 := (R.deSitter G Λ).1 hdS
  have hRLp := R.RL_pos
  obtain ⟨-, -, D, hD, -⟩ := Bridge.sphere_strings_deSitter H R H.four_le hRL
    MeasureTheory.Measure.addHaar Quaternion.finrank_eq_four γ (fun l => (hrings l).1)
    (fun l => (hrings l).2.1) (fun l => (hrings l).2.2.1) (fun l => (hrings l).2.2.2) hsph.1
    hsph.2.1 hsph.2.2.1
  refine ⟨by rw [hΛeq]; positivity, hΛeq, D, hD, ?_⟩
  rw [Weighting.eq_toSphere_of_invariant MeasureTheory.Measure.addHaar ν,
    Weighting.integral_normalized]
  exact Center.sphere_strings_centered MeasureTheory.Measure.addHaar H R H.four_le hRL D hsph.1
    hsph.2.1 hsph.2.2.1 ξ₀

open scoped Quaternion in
/-- **The strings of a sphere that an observer counts** (Sec. II, after Eq. (N)): the
count of `sphere_strings` is the average over the drawing's rotations.  For an observer at rest at
the cell `B`, the `L/2` rings through his cell pass through his place (Sec. II),
so they are not turned with the rest of the drawing; the other rings, whose position relative to
his place is no part of the state, are turned about the center with a weighting that prefers no
rotation, as the whole drawing is, and keep the average.  His count is the average
`N_s(r)(1 − 2/L + 4/L²)`, plus the number of his rings that cross the sphere, less `(L/2)(r/R_Λ)²`
(`Center.observer_strings_mean`): each of his rings counts at most once, whereas the average gives
it the weight `(r/R_Λ)²`, so his count exceeds the average by at most `(L/2)(1 − r²/R_Λ²)`.
Sources: Postulate 1's first sentence applied to the count (no rotation preferred); Postulate 2's
fourth clause, which gives `4 ≤ L`; the conditions `R.L = L` and the sphere of the drawing.  It
takes the register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem observer_count (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (ν : MeasureTheory.Measure (Metric.sphere (0 : ℍ) 1)) (hν : P1.no_rotation_preferred ν)
    (D : Crossing.Drawing H.Loop ℍ R.RL) (B : H.Cell) {s r : ℝ}
    (hsph : Condition.drawn_sphere R s r) (ξ₀ : {q : ℍ // q ∈ Metric.sphere (0 : ℍ) 1}) :
    ((D.restrict (· ∈ H.through B)).strings (R.RL • (ξ₀ : ℍ)) s : ℝ) +
        ∫ q, (((D.restrict (· ∉ H.through B)).rotate (Center.leftRot q)).strings
          (R.RL • (ξ₀ : ℍ)) s : ℝ) ∂ν =
      R.Ns r * (1 - 2 / R.L + 4 / R.L ^ 2) +
        (D.restrict (· ∈ H.through B)).strings (R.RL • (ξ₀ : ℍ)) s - R.L / 2 * (r / R.RL) ^ 2 ∧
    ((D.restrict (· ∈ H.through B)).strings (R.RL • (ξ₀ : ℍ)) s : ℝ) +
        ∫ q, (((D.restrict (· ∉ H.through B)).rotate (Center.leftRot q)).strings
          (R.RL • (ξ₀ : ℍ)) s : ℝ) ∂ν ≤
      R.Ns r * (1 - 2 / R.L + 4 / R.L ^ 2) + R.L / 2 * (1 - r ^ 2 / R.RL ^ 2) := by
  have := hν.1
  have := hν.invariant
  rw [Weighting.eq_toSphere_of_invariant MeasureTheory.Measure.addHaar ν,
    Weighting.integral_normalized]
  obtain ⟨h1, h2⟩ := Center.observer_strings_mean MeasureTheory.Measure.addHaar H H.four_le D B
    R.RL_pos hsph.1 hsph.2.1 hsph.2.2.1 ξ₀
  rw [Center.sphere_strings_centered MeasureTheory.Measure.addHaar H R H.four_le hRL D hsph.1
    hsph.2.1 hsph.2.2.1 ξ₀] at h1
  have hRL' : R.L = L := hRL
  rw [← hRL'] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h1, div_pow]
  linarith

open scoped Quaternion in
/-- **The observer's own rings on a sphere** (Sec. II, after Eq. (N)): the count of an observer at
rest exceeds the average `N_s(r)(1 − 2/L + 4/L²)` of `sphere_strings` by at most
`(L/2)(1 − r²/R_Λ²)` (`observer_count`), which is at most the fraction `R_Λℓ_c/πr²` of `N_s(r)`
(the arithmetic of `Reg.observer_rings`; `1.3×10⁻⁹` at `r = 1 m`,
`Numerics.observer_fraction_1m`).  The statement is the bound that results: his count is at most
`N_s(r)(1 − 2/L + 4/L²) + N_s(r) R_Λℓ_c/πr²`.  Sources: those of `observer_count`: Postulate 1's
first sentence applied to the count (no rotation preferred); Postulate 2's fourth clause, which
gives `4 ≤ L`; the conditions `R.L = L` and the sphere of the drawing.  It takes the register, the
structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem observer_rings (H : Horizon L) (R : Reg) (hRL : Condition.same_L R L)
    (ν : MeasureTheory.Measure (Metric.sphere (0 : ℍ) 1)) (hν : P1.no_rotation_preferred ν)
    (D : Crossing.Drawing H.Loop ℍ R.RL) (B : H.Cell) {s r : ℝ}
    (hsph : Condition.drawn_sphere R s r) (ξ₀ : {q : ℍ // q ∈ Metric.sphere (0 : ℍ) 1}) :
    ((D.restrict (· ∈ H.through B)).strings (R.RL • (ξ₀ : ℍ)) s : ℝ) +
        ∫ q, (((D.restrict (· ∉ H.through B)).rotate (Center.leftRot q)).strings
          (R.RL • (ξ₀ : ℍ)) s : ℝ) ∂ν ≤
      R.Ns r * (1 - 2 / R.L + 4 / R.L ^ 2) + R.RL * R.ℓc / (R.pi * r ^ 2) * R.Ns r := by
  have hcount := (observer_count H R hRL ν hν D B hsph ξ₀).2
  obtain ⟨hs0, hs2, hr2, hr0⟩ := hsph
  have hRLp := R.RL_pos
  -- the areal radius is positive: `r² = s²(1 − s²/4R_Λ²) ≥ s²/2`
  have hsq : 0 < s ^ 2 := by positivity
  have h4 : s ^ 4 / (4 * R.RL ^ 2) ≤ s ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hs2 hsq.le]
  have hr2pos : 0 < r ^ 2 := by rw [hr2]; linarith
  have hrpos : 0 < r := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h] at hr2pos
      norm_num at hr2pos
    · exact h
  have hNs : 0 < R.Ns r := by
    reg_facts R
    rw [R.bulk_counts r]; unfold Reg.n; positivity
  have hfrac := (R.observer_rings r hrpos).2.1
  rw [div_le_iff₀ hNs] at hfrac
  linarith

open scoped Quaternion in
open Classical in
/-- **The entropy of a sphere's strings** (Sec. II, "Counting in the bulk": "A sphere of radius `r`
about a body holds the strings that cross its surface, and its entropy is one bit for each string,
its sense, as on a horizon.").  The sphere is that of a drawing `D` of the largest rings as great
circles of the three-sphere of radius `R_Λ`, the points of the three-sphere at the distance `s` from
`p`.  The strings it holds are those on the rings that have a point inside it
(`Crossing.Drawing.Crosses`), `D.strings p s` of them (`Crossing.Drawing.strings`, the count that
`sphere_strings` averages).  The state of these strings is taken to be the marginal of the
register's state: the joint distribution of their senses, the other strings having any senses
(`Entropy.marginalOn`).  The register's state is the product of the strings' own (`hfree`), as in
`horizon_entropy`, and each string that the sphere holds has the Gibbs weight of its two senses at
any inverse temperature `β` (`hq`, the premise `Thermo.senses_thermal` taken for the family of those
strings; the strings that the sphere does not hold need not be thermal).  The paper's "as on a
horizon" is this reading: a horizon's entropy is that of its strings (`Bridge.horizonEntropy`), and
a sphere's is that of the strings it holds.  The marginal is the product of the strings' own
(`Entropy.marginalOn_jointProb`), each string holds one bit, and the entropy, in nats, is the number
of the strings times `ln 2`, the paper's `k_B ln 2` per string (`Bridge.strings_entropy`).  The
statement holds for every drawing, point and distance, and needs no condition on them.  With `p` on
the three-sphere (`Condition.on_three_sphere`) and the sphere of `Condition.drawn_sphere` it is the
paper's sphere, round with the radius `r` (`Crossing.sphere_round`, which `sphere_areal_radius`
states in the space of the solution without a mass), and a ring with a point inside it has a point
on its surface (`Crossing.antipode_outside`).  It does not state the average count `N_s(r)`
(`sphere_strings`), or that a body lies at the center.  Sources: the state of free strings, the
product of their own (thermodynamics; `hfree`); the thermal state of each string that the sphere
holds, over the string's two senses (thermodynamics; `hq`); the two senses of a string with one
energy, by Postulate 2's clause on directions (the field `hdir` of `Tick`, `Qubit.Tick.energy_eq`).
It takes the register, the structure `Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem sphere_entropy (H : Horizon L) (R : Reg) (D : Crossing.Drawing H.Loop ℍ R.RL) (p : ℍ)
    (s : ℝ) (T : H.Loop → Qubit.Tick L) (β : ℝ) (En : ℂ → ℝ)
    (P : (H.Loop → Bool) → ℝ) (q : H.Loop → ℝ) (hfree : Thermo.free_strings H P q)
    (hq : Thermo.senses_thermal (fun l : {l // D.Crosses p s l} => T l) β En (fun l => q l)) :
    Entropy.shannon (Entropy.marginalOn P (Finset.univ.filter (D.Crosses p s)))
      = D.strings p s * Real.log 2 :=
  Bridge.strings_entropy H T β En P q hfree _ (fun l hl => hq ⟨l, (Finset.mem_filter.1 hl).2⟩)

open scoped Quaternion in
/-- **The sphere of the drawing is a round sphere of areal radius `r`** (Sec. II: "a sphere of
areal radius `r`, the `r` for which the sphere's area is `4πr²`").  The solution without a mass
has the constant `Λ = 3/R_Λ²` (`hdS`, derived in Sec. IV.D; `deSitter_horizon`), so its space at an
instant, the points `x` with `‖x‖² = 3/Λ`, is the three-sphere of radius `R_Λ`.  The first part:
every largest ring, a closed spacelike geodesic of that space of length `Lℓ_c` (`hrings`), lies on
it, so it is the three-sphere on which the rings are drawn.  The second part: about a
point `p` of it the points of space at the distance `s` from `p` are the points `κp + y` with `y`
orthogonal to `p` and `‖y‖ = r`, `κ = 1 − s²/2R_Λ²`, a round sphere of radius `r` in the
three-dimensional hyperplane through `κp` orthogonal to `p`, whose area is `4πr²`, the area of a
round sphere, which the files do not compute (`Crossing.sphere_round`).  The derived statement
gives the radius of the space, `√(3/Λ) = R_Λ`, and the description of the sphere in it is geometry
that takes no premise; no part rests on Postulate 2's sentence alone.  Sources: the constant of
the solution without a mass (`Derived`, `deSitter_horizon`); Postulate 2's last sentence with
Sec. II's largest ring, read in that solution (the rings as geodesics); the conditions: the sphere
of the drawing, and `p` on the three-sphere of radius `R_Λ`.  It takes the register, the structure
`Horizon`, which carries Postulate 2's clauses on incidence. -/
theorem sphere_areal_radius (H : Horizon L) (R : Reg) {Λ : ℝ} (G : ℝ)
    (hdS : Derived.deSitter_horizon R G Λ)
    (γ : H.Loop → Geodesic.Curve ℝ ℍ) (hrings : P2.rings_geodesics H R Λ γ) {s r : ℝ}
    (hsph : Condition.drawn_sphere R s r) (p : ℍ) (hp : Condition.on_three_sphere R p) :
    (∀ l t, ‖((γ l).pos t).2‖ = R.RL) ∧
    {x : ℍ | ‖x‖ = Real.sqrt (3 / Λ) ∧ ‖x - p‖ = s} =
      {x | ∃ y : ℍ, inner ℝ y p = 0 ∧ ‖y‖ = r ∧ x = (1 - s ^ 2 / (2 * R.RL ^ 2)) • p + y} := by
  -- the constant is the derived one of the solution without a mass
  have hΛeq : Λ = 3 / R.RL ^ 2 := (R.deSitter G Λ).1 hdS
  have hRLp := R.RL_pos
  have e : Real.sqrt (3 / Λ) = R.RL := by
    rw [hΛeq, show 3 / (3 / R.RL ^ 2) = R.RL ^ 2 by field_simp, Real.sqrt_sq hRLp.le]
  refine ⟨fun l t => ?_, ?_⟩
  · -- a ring lies in the space at an instant, the points with `‖x‖² = 3/Λ`
    have h1 := (hrings l).1.1 t
    unfold Geodesic.form at h1
    rw [(hrings l).2.2.1 t, inner_zero_left, neg_zero, zero_add, real_inner_self_eq_norm_sq] at h1
    rw [← e, ← h1, Real.sqrt_sq (norm_nonneg _)]
  · rw [e]
    exact Crossing.sphere_round R.RL_pos.ne' hp hsph.1.le hsph.2.2.2 hsph.2.2.1

/-! ## The sentences that the files had not stated (v18-65)

The results below state sentences of the paper that the files took in words up to v18-64: the
three-page site of the derivation marked them "No Lean statement" or "Not stated in Lean".  Each
takes its premises as the results above do. -/

/-! ### Sec. II: a ring's string, the lap, the bits that move and the state in step, the two
senses, the hidden phase, the free tick's one factor, the bit kept -/

/-- **Every ring carries exactly one string, of `L` bits** (Sec. II: "By the definition of a
cell, every ring carries exactly one string: each of its cells holds one bit of it, and those bits
form a string of Postulate 1").  A cell holds one bit of each ring through it, so the cells hold a
bit for every pair of a cell and a ring through it.  These bits correspond one to one to a family
of strings, one for each ring (`Horizon.ringStrings`), and the string of a ring has one bit on
each of the ring's `L` cells.  The statement is of the register alone and names no state of the
strings, so it holds in every state, with a mass, which is a state of strings, or without one
(Sec. IV.A: "Nor does a mass shorten the rings").  Sources: Sec. II's definitions of a cell and
of a largest ring, as the structure `Horizon` carries them. -/
theorem ring_one_string (H : Horizon L) :
    Nonempty (({p : H.Cell × H.Loop // p.1 ∈ H.cells p.2} → Bool) ≃
      (∀ l : H.Loop, {x // x ∈ H.cells l} → Bool)) ∧
    ∀ l : H.Loop, Fintype.card {x // x ∈ H.cells l} = L :=
  ⟨⟨H.ringStrings⟩, H.card_ring⟩

/-- **`L` ticks of the shift make one lap** (Sec. II: "`L` ticks of the shift make one lap of a
largest ring: the lap time is `Lt_c`").  `bits k z` is the bit on the cell at the place `z` at the
tick `k`, for a free string of the sense `σ`, and the shift moves every bit one cell on per tick
(`hshift`, Postulate 1).  A place is the number of a cell in a numbering of its ring
(`Horizon.Positions.pos`).  One lap later the string is as it was, at every tick, the first part.
For `0 < k < L` the bit that sat at the place `p` is not at `p` after `k` ticks (`bits_move` says
where it is), the second part, arithmetic on the places that holds without `hshift`.  So the lap
time is `L` ticks, `Lt_c` (`Reg.lap_time` gives it as `2πR_Λ/c`).  Sources: Postulate 1's shift
for the string's bits (`hshift`). -/
theorem lap (σ : Bool) (bits : ℕ → ZMod L → Bool) (hshift : P1.shift σ bits) (p : ZMod L) :
    (∀ k, bits (k + L) = bits k) ∧
      ∀ k, 0 < k → k < L → p + k • Strings.step σ ≠ p := by
  have ha := Strings.after_of_shift σ bits hshift
  refine ⟨fun k => ?_, fun k => (Strings.bits_move σ (bits 0) p 0 k).2.2.2⟩
  rw [ha (k + L), ha k, ← (Strings.bits_move σ (bits 0) 0 k L).2.1]
  exact (Strings.bits_move σ (Strings.after σ (bits 0) k) 0 0 0).2.2.1

/-- **The bits move** (Postulate 1: "The shift moves every bit of a string one cell along its ring
per tick").  `bits k z` is the bit on the cell at the place `z` at the tick `k`, for a free string
of the sense `σ` against the numbering, and the shift moves every bit one cell on per tick
(`hshift`).  A place is the number of a cell in a numbering of its ring
(`Horizon.Positions.pos`).  The bit that sat at the place `p` sits `k` places on in the string's
sense after `k` ticks, the first part; `j` ticks and then `k` ticks are `j + k` ticks, the second
part; one lap returns the string, the third part; and for `0 < k < L` the bit of `p` is no longer
at `p`, the fourth part, arithmetic on the places that holds without `hshift`.  Sources:
Postulate 1's shift for the string's bits (`hshift`). -/
theorem bits_move (σ : Bool) (bits : ℕ → ZMod L → Bool) (hshift : P1.shift σ bits)
    (p : ZMod L) (j k : ℕ) :
    bits k (p + k • Strings.step σ) = bits 0 p ∧
      (∀ z, bits (j + k) (z + k • Strings.step σ) = bits j z) ∧
      bits L = bits 0 ∧
      (0 < k → k < L → p + k • Strings.step σ ≠ p) := by
  have ha := Strings.after_of_shift σ bits hshift
  refine ⟨?_, fun z => ?_, ?_, (Strings.bits_move σ (bits 0) p j k).2.2.2⟩
  · rw [ha k]
    exact (Strings.bits_move σ (bits 0) _ j k).1
  · rw [ha (j + k), ha j, ← (Strings.bits_move σ (bits 0) z j k).2.1]
    exact (Strings.bits_move σ (Strings.after σ (bits 0) j) z 0 k).1
  · rw [ha L]
    exact (Strings.bits_move σ (bits 0) 0 0 0).2.2.1

/-- **A reading is local, and one cell presents the probability `m/L` of Eq. (raqm) over a lap**
(Sec. IV.A: "The bits of a string are the `L` possible outcomes of one measurement of its qubit
(Postulate 1), so the probability of the outcome `1` is the share of the bits that are `1`, their
number over `L`: Eq. (raqm) holds.  The share is present at every cell over a lap: a reading at a
cell returns the string's bit there, and in one lap the shift brings each of its `L` bits to the
cell once (Postulate 1).").  `bits k z` is the bit on the cell at the place `z` at the tick `k`,
for a free string of the sense `σ`, and the shift moves every bit one cell on per tick (`hshift`,
Postulate 1).  A place is the number of a cell in a numbering of its ring
(`Horizon.Positions.pos`).  A reading at the cell at the place `x` at the tick `k` returns
`bits k x`.  The first part is the paper's sentence: the frequency of the outcome `1` in the
readings at that one cell over a lap is the probability of the outcome `1` in the state of the
string (`Qubit.stringState`, Eqs. (qubit) and (raqm)) whose `m` is the number of the string's 1s,
whatever its position `n`.  That `m` is at most `L`, so the state is a unit vector.  For every
place `p` exactly one tick `k < L` of a lap carries the bit of `p` to `x`, the second part,
arithmetic on the places that holds without `hshift`, and at that tick `x` holds the bit that sat
on `p`, the third part.  So the number of the lap's ticks at which `x` holds a `1` is the number
of the string's 1s, the same at every cell, the fourth part; and the frequency with which the
reading at `x` returns the bit of a given place is `1/L`, the fifth part, arithmetic on the
places, the statement of `P1.ring_bits_alike` for that frequency.  The number of 1s is the same
at every tick, the sixth part (Sec. II: "A string is free between interactions (below): nothing
but the shift happens to its bits (Postulate 1).").  No further number keeps the azimuth for a
string or for a cell.  Sources: Postulate 1's shift for the string's bits (`hshift`); `L ≠ 0`. -/
theorem cell_reads [NeZero L] (σ : Bool) (bits : ℕ → ZMod L → Bool) (hshift : P1.shift σ bits)
    (x : ZMod L) (n : ℕ) :
    (((range L).filter (fun k : ℕ => bits k x = true)).card : ℝ) / L
      = Qubit.bornProb (Qubit.proj
          (Qubit.stringState L (univ.filter (fun q => bits 0 q = true)).card n)) Qubit.e₁ ∧
    (∀ p : ZMod L, ∃! k : ℕ, k < L ∧ p + k • Strings.step σ = x) ∧
    (∀ (p : ZMod L) (k : ℕ), p + k • Strings.step σ = x → bits k x = bits 0 p) ∧
    ((range L).filter (fun k : ℕ => bits k x = true)).card
        = (univ.filter (fun q => bits 0 q = true)).card ∧
    (∀ p : ZMod L,
      (((range L).filter (fun k : ℕ => p + k • Strings.step σ = x)).card : ℝ) / L = 1 / L) ∧
    ∀ k : ℕ, (univ.filter (fun q => bits k q = true)).card
      = (univ.filter (fun q => bits 0 q = true)).card := by
  have ha := Strings.after_of_shift σ bits hshift
  have hfil : (range L).filter (fun k : ℕ => bits k x = true)
      = (range L).filter (fun k : ℕ => Strings.after σ (bits 0) k x = true) :=
    Finset.filter_congr fun k _ => by rw [ha k]
  obtain ⟨h1, -, h3⟩ := Strings.cell_frequency σ (bits 0) x
  have hc : ((range L).filter (fun k : ℕ => bits k x = true)).card
      = (univ.filter (fun q => bits 0 q = true)).card := by rw [hfil]; exact h1
  refine ⟨by rw [Qubit.share_stringState, hc], fun p => ?_, fun p k h => ?_, hc, h3, fun k => ?_⟩
  · obtain ⟨k, ⟨hk, h⟩, hu⟩ := Strings.cell_meets_each_bit σ x p
    exact ⟨k, ⟨hk, (Strings.holds_iff σ _ p k).1 h⟩,
      fun k' hk' => hu k' ⟨hk'.1, (Strings.holds_iff σ _ p k').2 hk'.2⟩⟩
  · rw [ha k]
    exact (Strings.holds_iff σ _ p k).2 h (bits 0)
  · have hk : univ.filter (fun q => bits k q = true)
        = univ.filter (fun q => Strings.after σ (bits 0) k q = true) :=
      Finset.filter_congr fun q _ => by rw [ha k]
    rw [hk]
    exact Strings.count_after σ (bits 0) k

/-- **The shift leaves a string's state as it is** (Sec. II: "By a string's position we mean its
position against other strings, each taken along its own sense.  The shift moves every string one
cell, so it moves no string against another.").  The string sits at the place `p`, has the sense
`σ` and the bits `b` in time; the string against which its position is counted sits at the place
`q`, has the sense `σ'` and the bits `b'`.  A place is the number of a cell in a numbering of its
ring (`Horizon.Positions.pos`).  The shift moves every bit of each one cell on per tick (`hshift`,
`hshift'`, Postulate 1), so after `k` ticks the bit that sat at `p` sits at `p + k • step σ` and
the bit that sat at `q` at `q + k • step σ'`, the first two parts.  The string's position is the
difference of the two own counts (`Strings.own`), the `n` of `Qubit.stringState`; at the places
that the premise gives, that difference is the one before, so the state of the string with `m` 1s
is the state before, the third part, arithmetic on those places that holds without `hshift`
(`Strings.state_in_step`).  The numbering is a choice, another numbering gives another `n`
(`Main.numbering_start`), and in every numbering the shift leaves `n` as it is.  Sources:
Postulate 1's shift for the two strings' bits (`hshift`, `hshift'`). -/
theorem state_in_step (σ σ' : Bool) (b b' : ℕ → ZMod L → Bool) (hshift : P1.shift σ b)
    (hshift' : P1.shift σ' b') (p q : ZMod L) (m k : ℕ) :
    b k (p + k • Strings.step σ) = b 0 p ∧
    b' k (q + k • Strings.step σ') = b' 0 q ∧
    Qubit.stringState L m (Strings.own σ (p + k • Strings.step σ)
        - Strings.own σ' (q + k • Strings.step σ')).val
      = Qubit.stringState L m (Strings.own σ p - Strings.own σ' q).val := by
  have ha := Strings.after_of_shift σ b hshift
  have ha' := Strings.after_of_shift σ' b' hshift'
  refine ⟨?_, ?_, Strings.state_in_step σ σ' m k p q⟩
  · rw [ha k]
    exact (Strings.bits_move σ (b 0) _ 0 k).1
  · rw [ha' k]
    exact (Strings.bits_move σ' (b' 0) _ 0 k).1

/-- **No law marks a cell of a ring as its first** (Sec. II: "Every law is the same at every cell
and on every ring through it (Postulate 2), so one that marked a cell of a ring as its first would
mark them all: no law gives a ring a first cell.").  `f x l` is
what a law gives at the cell `x` of the ring `l`, here a value in `ZMod L`.  The law has one value
at every two cells of a ring, so whatever it marks at one cell of the ring `l` it marks at every
cell of it, and it marks no cell as the first, the first part.  The second and third parts exclude
a law that gives at every cell a place `p` counted from that same cell: if it gave `p − P.pos l x`
at the cell `x` and `p − P.pos l y` at the cell `y`, then `x = y`, and for two different cells the
two values cannot both hold.  A place counted from one first cell is the subject of
`Main.no_count_from_cell`.  A numbering of the cells of a ring is a choice, and where it starts is
the subject of `Main.numbering_start`.  Sources: Postulate 2's clause that no cell differs
from another and its clause on directions, each for the law `f` (`hsym`, `hdir`), and no other
premise; the order of each ring's cells as a numbering (the structure `Positions`); and the
conditions: `x` and `y` are cells of the ring `l`.  It takes the register, the structure `Horizon`,
which carries Postulate 2's clauses on incidence. -/
theorem no_first_cell (H : Horizon L) (P : H.Positions) (f : H.Cell → H.Loop → ZMod L)
    (hsym : P2.homogeneous H f) (hdir : P2.directions H f) (l : H.Loop) (x y : H.Cell)
    (hx : Condition.on_ring H l x) (hy : Condition.on_ring H l y) :
    (∀ mark : ZMod L → Prop, mark (f x l) ↔ mark (f y l)) ∧
      (∀ p : ZMod L, f x l = p - P.pos l x → f y l = p - P.pos l y → x = y) ∧
      (x ≠ y → ∀ p : ZMod L, ¬ (f x l = p - P.pos l x ∧ f y l = p - P.pos l y)) :=
  Strings.no_first_cell P f hsym hdir l x y hx hy

/-- **No law counts a place from a first cell of a ring** (Sec. II: "Every law is the same at every
cell and on every ring through it (Postulate 2), so one that marked a cell of a ring as its first
would mark them all: no law gives a ring a first cell.").  `o l` is a cell chosen as the first of
each ring `l`, anywhere, and
`F a` is what a law reads of a place `a` counted from it, so that at
the cell `x` of the ring `l` the law gives `F (P.pos l x − P.pos l (o l))`.  If that law obeys
Postulate 2's clause that no cell differs from another and its clause on directions, then
`F a = F b` for all places `a` and `b`: whatever a law reads of a place counted from a first cell,
it reads the same at every place, wherever the first cell is put.  `P` is any numbering of the
rings' cells, so no law fixes where a numbering starts.  Sources: Postulate 2's clause that no cell
differs from another and its clause on directions, each for the law that reads `F` of the place
counted from `o` (`hsym`, `hdir`), and no other premise; the order of each ring's cells as a
numbering (the structure `Positions`); Postulate 2's fourth clause, which gives `4 ≤ L` and so
`L ≠ 0` (the structure `Horizon`, `Horizon.four_le`). -/
theorem no_count_from_cell (H : Horizon L) {V : Type*} (P : H.Positions)
    (o : H.Loop → H.Cell) (F : ZMod L → V)
    (hsym : P2.homogeneous H (fun x l => F (P.pos l x - P.pos l (o l))))
    (hdir : P2.directions H (fun x l => F (P.pos l x - P.pos l (o l)))) (a b : ZMod L) :
    F a = F b := by
  have : NeZero L := ⟨by have := H.four_le; omega⟩
  exact Strings.no_count_from_cell P o F hsym hdir a b

/-- **Where a numbering of the cells starts is a choice.**  Sec. II defines a ring as a closed line
with its cells as places on it, so the cells of a ring follow one another in an order;
`Horizon.Positions` carries that order as a numbering, the cell numbered `z + 1` following the
cell numbered `z`.  No law fixes where a ring's numbering starts (`Main.no_count_from_cell`).
Starting the numbering of the ring `l` `c` places further on, with every other ring numbered as
before, gives another numbering `P'`, with the same order, the first two parts.  For a
string on `l` and a string on another ring against which its position is counted, of any senses,
the difference of their own counts, the form in which the files state a position against another
string, each along its own sense, whose value is the `n` of `Main.state_in_step`, changes by the
constant `−Strings.own σ c`, which is `−c` or `c`, the third part.  In the new numbering the shift
leaves the difference as it is, the fourth part, as in every numbering.  The statement does not
say that every numbering of one order arises so.  Sources: the order of each ring's cells as a
numbering, as the structure `Positions` carries it.  It takes the register, the structure `Horizon`,
which carries Postulate 2's clauses on incidence. -/
theorem numbering_start (H : Horizon L) (P : H.Positions) (l : H.Loop) (c : ZMod L) :
    ∃ P' : H.Positions, (∀ x, P'.pos l x = P.pos l x - c) ∧
      (∀ l', l' ≠ l → ∀ x, P'.pos l' x = P.pos l' x) ∧
      (∀ (σ σ' : Bool) (l' : H.Loop), l' ≠ l → ∀ x y : H.Cell,
        Strings.own σ (P'.pos l x) - Strings.own σ' (P'.pos l' y)
          = Strings.own σ (P.pos l x) - Strings.own σ' (P.pos l' y) - Strings.own σ c ∧
        (Strings.own σ c = c ∨ Strings.own σ c = -c)) ∧
      ∀ (σ σ' : Bool) (l' : H.Loop) (x y : H.Cell) (k : ℕ),
        Strings.own σ (P'.pos l x + k • Strings.step σ)
            - Strings.own σ' (P'.pos l' y + k • Strings.step σ')
          = Strings.own σ (P'.pos l x) - Strings.own σ' (P'.pos l' y) :=
  Strings.numbering_start P l c

/-- **A translation along a ring can go two ways** (Sec. II: "The shift (Postulate 1) is a
translation along the ring, and a translation along a ring can go two ways, with the ring or
against it: the two senses").  A cell `y` is one step from a cell `x` along the ring `l` exactly
when its position is one ahead of the position of `x` or one behind it, and these are two
different positions.  Sources: the order of each ring's cells as a numbering (the structure
`Positions`) and Postulate 2's fourth clause, which gives `4 ≤ L` (the structure `Horizon`). -/
theorem two_senses (H : Horizon L) (P : H.Positions) (l : H.Loop) (x y : H.Cell) :
    (P.ringDist l x y = 1 ↔ P.pos l y = P.pos l x + 1 ∨ P.pos l y = P.pos l x - 1) ∧
      P.pos l x + 1 ≠ P.pos l x - 1 :=
  P.two_senses H.four_le l x y

/-- **No law fixes the sense** (Sec. II: "No law fixes which of the two it is, since none depends on
the direction in which a ring passes through a cell (Postulate 2).  So the sense is a property of
the string.").  `State` is the type of the strings that a law speaks of, each with its bits, its
place and its sense; `obeys σ` says that the string `σ`
obeys a law, and `sense σ` is its sense.  Reversing the direction of the ring exchanges the two
senses (`hrev`), and the law says of the reversed string what it says of the string (`hdir`).
Then under a law that some string obeys (`h₀`), strings of either sense obey it: the law does not
fix the sense, which takes both of its two values.  Sources: Postulate 2's sentence on directions;
the conditions: the reversal exchanges the senses, and some string obeys the law. -/
theorem no_law_fixes_sense {State : Type*} (obeys : State → Prop) (sense : State → Bool)
    (rev : State → State) (σ₀ : State) (hdir : P2.direction_free obeys rev)
    (hrev : Condition.reverses sense rev) (h₀ : Condition.obeys_law obeys σ₀) :
    ∀ v : Bool, ∃ σ, obeys σ ∧ sense σ = v :=
  fun v => Strings.no_law_fixes_sense obeys sense rev hrev hdir σ₀ h₀ v

/-- **No law reads a free tick** (Sec. II: "So no free tick changes the relative phase: what
changes from tick to tick is the global phase", with Postulate 1's "The global phase of a state is
hidden: no law depends on its value").  The free tick of either sense multiplies every state of a
string by one factor, a phase (`Qubit.Tick.factor_spec`, `Qubit.Tick.norm_factor`), so a law that
does not depend on the global phase (`hhidden`) reads the same off a state after the tick as before
it.  `2 ≤ L` (`hL`) enters there: on a ring of at least two cells a string can be a superposition
of the two outcomes, and the tick's factors on the outcomes and on that superposition are one.
Sources: Postulate 1's sentence on the global phase; the tick of a free string, of which the proof
takes the field `hfree`, Postulate 1's tick clause (the structure `Tick`); the condition
`2 ≤ L`.  It takes the states of the qubit, `Qubit.Vec`, as the states off which the law
reads. -/
theorem free_tick_hidden {α : Type*} (T : Qubit.Tick L) (hL : Condition.two_le L) (σ : Bool)
    (law : Qubit.Vec → α) (hhidden : P1.phase_hidden law) (v : Qubit.Vec) :
    law (Matrix.mulVec (T.U σ) v) = law v := by
  obtain ⟨γ, hγ⟩ := (Complex.norm_eq_one_iff (T.factor σ)).1 (T.norm_factor hL σ)
  have h : Matrix.mulVec (T.U σ) v = Complex.exp ((γ : ℂ) * Complex.I) • v := by
    rw [T.factor_spec hL σ v, hγ]
  rw [h]
  exact hhidden γ v

/-- **The free tick multiplies every state of a string by one factor, and that factor sets the
energy of either sense** (Sec. II: "A string's free tick therefore multiplies every state of the
string by one factor.  Taking the ring the other way turns a string of one sense into a string of
the other, with the same position along its own sense, and no law depends on that direction
(Postulate 2), so the factor is the same in either sense."  "By the definition of energy (above)
the global phase decreases by `Et_c/ℏ` per tick for a string of energy `E`.").  The field `hfree`
of `Tick` makes the tick of each sense multiply every state of the string by one factor, by
linearity, for `2 ≤ L` (`Qubit.Tick.one_factor`); the field `hdir` makes the two factors one
(`Qubit.Tick.same_factor`); and the energy of either sense, the energy of the factor of its tick
(`Qubit.Tick.energy`), is the energy of that one factor (`Qubit.Tick.factor_of`), whatever
function of the factor the energy is.  So the energy of a string is one for all its states and
for either sense.  Sources: the tick of a free string (the structure `Tick`, both fields); the
condition `2 ≤ L`. -/
theorem free_tick_factor (T : Qubit.Tick L) (hL : Condition.two_le L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ (σ : Bool) (v : Qubit.Vec), Matrix.mulVec (T.U σ) v = c • v) ∧
      ∀ (En : ℂ → ℝ) (σ : Bool), T.energy En σ = En c := by
  obtain ⟨c, hc, h⟩ := T.same_factor hL
  refine ⟨c, hc, h, fun En σ => ?_⟩
  unfold Qubit.Tick.energy
  rw [T.factor_of σ c (h σ)]

/-- **A string keeps its bit** (Sec. II: "Every string has kept its bit since: an interaction
changes its sense without making either likelier, and no law favors a sense (Postulate 2)").  The
strings `T l` are those of a bath at any inverse temperature `β`, the horizon or any other: "Any
bath, not only the horizon, weights the two senses equally, since their energy is the same at
every temperature" (Sec. II).  The probability `q l` of the first sense of the string `l` is its
Gibbs weight among the two (`hq`, the premise `Thermo.senses_thermal`, thermodynamics over what
the paper takes a string's configurations to be), and `1 − q l` is that of the other.  The two
senses have one energy (`Qubit.Tick.energy_eq`, the field `hdir` of `Tick`), so `q l = 1/2`
(`Entropy.gibbs_two_equal`).  The hot early universe was such a bath, an observation.  `flip s`
is the probability that an interaction changes the sense `s`, with `true` the sense with the
numbering.  It is the law of the interaction, and reversing the direction of the ring exchanges
the two senses, so it is the same for both (`hflip`, `P2.direction_free`).  After the interaction
either sense still has the probability `1/2`, so the string still holds one bit.  No vector of the
qubit and no Born probability enters.  Sources: the thermal state over the two senses
(thermodynamics, `hq`); Postulate 2's sentence on directions, for the law of the interaction; the
tick of each string, of which the proof takes the field `hdir` alone, Postulate 2's clause on
directions (the structure `Tick`), which gives the two senses one energy. -/
theorem bit_kept {ι : Type*} (T : ι → Qubit.Tick L) (En : ℂ → ℝ) (β : ℝ) (q : ι → ℝ)
    (hq : Thermo.senses_thermal T β En q) (flip : Bool → ℝ)
    (hflip : P2.direction_free flip (fun s => !s)) :
    ∀ l, q l * (1 - flip true) + (1 - q l) * flip false = 1 / 2 ∧
      (1 - q l) * (1 - flip false) + q l * flip true = 1 / 2 := by
  intro l
  have hf : flip true = flip false := hflip false
  have h1 : q l = 1 / 2 := by
    rw [hq l]; exact Entropy.gibbs_two_equal _ β ((T l).energy_eq En) true
  have h := Strings.bit_kept (fun s => if s then q l else 1 - q l) flip
    ⟨by simp [h1], by simp [h1]; norm_num⟩ hf
  simpa using h

/-! ### Sec. IV.A: the pairing of strings, the overlap and the return above the ceiling -/

/-- **The probability of a joint outcome is the share of the positions that show it**
(Sec. IV.A: "A joint measurement is one measurement, so its possible outcomes are the `L`
positions", and "no pairing of `L` positions shows more than `L` joint outcomes, so none shows
every joint outcome of a state that has more than `L` of them").  `e x` is the joint outcome at
the position `x`, the pairing, and `read x` the probability that the measurement's outcome is
the position `x`.  Each position is one possible outcome among the ring's (`halike`), and the
probability of a set of positions is the sum of theirs, so the probability that the measurement
shows the joint outcome `k` is the share of the positions that show it, `Pairing.freq e k`, a
multiple of one over the number of the positions, with a multiplier of at most `L`.  At most `L` joint outcomes have a frequency above
zero, and where more than `L` joint outcomes occur in a state, with `p k > 0`, the pairing gives
one of them the frequency zero.  The last two parts are counting and take only that no ring has
more than `L` cells (`hL`).  Sources: Postulate 1's bits as the possible outcomes, alike, on the
ring of one string, and no ring with more than `L` cells. -/
theorem joint_frequency {Cell K : Type*} [Fintype Cell] [Fintype K] [DecidableEq K] (L : ℕ)
    (read : Cell → ℝ) (e : Cell → K) (halike : P1.ring_bits_alike read)
    (hL : P1.ring_cells Cell L) :
    (∀ k, ∑ x ∈ univ.filter (fun x => e x = k), read x = Pairing.freq e k ∧
      ∃ n : ℕ, n ≤ L ∧ Pairing.freq e k = n / Fintype.card Cell) ∧
    (univ.filter (fun k => 0 < Pairing.freq e k)).card ≤ L ∧
    ∀ p : K → ℝ, L < (univ.filter (fun k => 0 < p k)).card →
      ∃ k, 0 < p k ∧ Pairing.freq e k = 0 := by
  have hL' : Fintype.card Cell ≤ L := hL
  refine ⟨fun k => ⟨Capacity.share_read read halike _, ?_⟩,
    (Pairing.shown_le_cells e).trans hL',
    fun p hp => Pairing.pairing_misses p (lt_of_le_of_lt hL' hp) e⟩
  obtain ⟨n, hn, hf⟩ := Pairing.freq_multiple e k
  exact ⟨n, hn.trans hL', hf⟩

/-- **Two qubits prepared apart: strings exact, pairing approximate** (Sec. IV.A: "Most product
states are not held exactly even at small `N`: two qubits prepared apart, with the fractions
`m₁/L` and `m₂/L`, have the joint frequency `m₁m₂/L²` for the outcome `(1,1)`, a multiple of `1/L`
only when `L` divides `m₁m₂`.  Postulate 1 fixes each string exactly, its fraction and position,
and the pairing only up to its `L` positions; such a state is held with its strings exact and its
pairing approximate").  `A` and `B` are the cells where the two strings read `1`, `m₁` and `m₂`
in number, each string fixed, and `L` here is the number of the ring's cells.  A pairing is a
one-to-one map `π` of the positions: the cell `x` of the first string is read with the cell `π x`
of the second.  With the bits alike (`halike`), in every pairing each string shows `1` with the
probability of its own fraction, exactly, and the outcome `(1,1)` has the probability of the
share of the positions where both read `1`, which is the product of the two fractions only if
`L` divides `m₁m₂`.  Some pairing brings that share within `1/L`, one cell, of the product, and
to the product where `L` divides `m₁m₂`.  Which pairing the register holds the postulates do not
say: two pairings of the same strings can differ (`Pairing.pairing_not_fixed`).  For most
fractions `L` does not divide the product (`Pairing.most_products_not_shown`).  Sources:
Postulate 1's bits as the possible outcomes, alike, on the ring of one string. -/
theorem product_state {Cell : Type*} [Fintype Cell] [DecidableEq Cell] [Nonempty Cell]
    (read : Cell → ℝ) (A B : Finset Cell) (halike : P1.ring_bits_alike read) :
    (∀ π : Equiv.Perm Cell,
      (∑ x ∈ A, read x = A.card / Fintype.card Cell ∧
        ∑ x ∈ univ.filter (fun x => π x ∈ B), read x = B.card / Fintype.card Cell) ∧
      ∑ x ∈ A.filter (fun x => π x ∈ B), read x
        = ((A.filter (fun x => π x ∈ B)).card : ℝ) / Fintype.card Cell ∧
      (∑ x ∈ A.filter (fun x => π x ∈ B), read x
          = ((A.card : ℝ) / Fintype.card Cell) * (B.card / Fintype.card Cell) →
        Fintype.card Cell ∣ A.card * B.card)) ∧
    ∃ π : Equiv.Perm Cell,
      |∑ x ∈ A.filter (fun x => π x ∈ B), read x
        - ((A.card : ℝ) / Fintype.card Cell) * (B.card / Fintype.card Cell)|
          < 1 / Fintype.card Cell ∧
      (Fintype.card Cell ∣ A.card * B.card → ∑ x ∈ A.filter (fun x => π x ∈ B), read x
        = ((A.card : ℝ) / Fintype.card Cell) * (B.card / Fintype.card Cell)) := by
  have hL : 0 < Fintype.card Cell := Fintype.card_pos
  have hshare := Capacity.share_read read halike
  refine ⟨fun π => ⟨⟨hshare A, ?_⟩, hshare _, fun h => ?_⟩, ?_⟩
  · rw [hshare, Pairing.card_paired B π]
  · rw [hshare] at h
    exact Pairing.product_not_shown A B π hL h
  · obtain ⟨π, hnear, hexact⟩ := Pairing.pairing_within_one_cell A B hL
    exact ⟨π, by rw [hshare]; exact hnear, fun hdvd => by rw [hshare]; exact hexact hdvd⟩

/-- **`N` exact strings read in step** (Sec. IV.A: "The register therefore holds, at any `N`,
something definite in kind: `N` exact strings read in step, in some pairing, with a phase on each
block").  `bits i x` is the bit of the string `i` at the position `x`, and the pairing is the
bits of the `N` strings at each position (`Pairing.inStep`).  With the bits alike (`halike`), the
probability of a joint outcome `σ` is the share of the positions that show it, a multiple of one
over the number of the positions; these probabilities sum to one; and on each string the outcome
`1` has the probability of the string's own fraction of 1s, in the pairing and by the string
alone, so every string is exact whatever the pairing.  The phase on each block is one of the
block's cyclic positions (`Pairing.BlockPhase`); where the frequencies are those of a state, the
frequencies and the blocks' phases give the state (`Pairing.state_of_strings`).  Sources:
Postulate 1's bits as the possible outcomes, alike, on the ring of one string. -/
theorem strings_in_step {Cell : Type*} [Fintype Cell] [Nonempty Cell] (N : ℕ)
    (read : Cell → ℝ) (bits : Fin N → Cell → Bool) (halike : P1.ring_bits_alike read) :
    (∀ σ, ∑ x ∈ univ.filter (fun x => Pairing.inStep bits x = σ), read x
        = Pairing.freq (Pairing.inStep bits) σ ∧
      ∃ n : ℕ, Pairing.freq (Pairing.inStep bits) σ = n / Fintype.card Cell) ∧
    ∑ σ, Pairing.freq (Pairing.inStep bits) σ = 1 ∧
    ∀ i, ∑ σ ∈ univ.filter (fun σ : Fin N → Bool => σ i = true),
        Pairing.freq (Pairing.inStep bits) σ = Capacity.frac (bits i) univ ∧
      ∑ x ∈ univ.filter (fun x => bits i x = true), read x = Capacity.frac (bits i) univ := by
  have hL : 0 < Fintype.card Cell := Fintype.card_pos
  obtain ⟨hmult, hsum, hmarg⟩ := Pairing.strings_in_step bits hL
  refine ⟨fun σ => ⟨Capacity.share_read read halike _, hmult σ⟩, hsum, fun i => ⟨hmarg i, ?_⟩⟩
  rw [Capacity.share_read read halike]
  unfold Capacity.frac
  rw [card_univ]

/-- **The overlap above the ceiling** (Sec. IV.A: "In the random state the last qubit has a
different conditional state, a superposition, for each joint outcome of the others, whatever the
order of the strings, and above `log₂L` its string has too few cells to hold them all", and
"What the register holds instead gives the missing outcomes probability zero, so its overlap with
the random state is at most the probability that the random state gives the outcomes that
remain").  `held ω` is the amplitude that the state the register holds gives the joint outcome
`ω = (k, v)`, the other qubits showing `k` and the last qubit the bit `v`, and `ψ` is the state
that the circuit calls for.  `χ k` stands for the conditional state that `ψ` gives the last
qubit given `k` (`hχ`).  `e x` is the joint outcome of the other qubits at the position `x`, and
`b x` is the last qubit's bit there.  The block of `e x` is taken to hold the conditional state
`χ (e x)` that `ψ` gives its joint outcome, as the paper's sentence has the string hold the
random state's conditional states: the labels are those of `ψ`, not of `held`.  The premise is
Postulate 1's possible outcomes for the measurement of the last qubit given the others, its
conditioned outcomes (`hout`): a conditional state that occurs with a bit in what the register
holds, the probabilities `|held (k, v)|²` of the joint outcomes `k` that give the state summing
to more than zero, has that bit at a cell of a block that holds the state.  The results on codes
take the premise so, with the conditional states of the state that the circuit calls for and the
probabilities of the state that the register holds.  A conditioned outcome is not a joint
outcome: several joint outcomes may give the last qubit one conditional state, and a product
state gives it one for all that occur (`Conditional.product_one_state`).  Where every joint
outcome has a conditional state of its own in `ψ` (`hdiff`), a conditioned outcome is one joint
outcome, and the premise is then that a joint outcome which occurs in what the register holds is
the outcome at a position.  So the outcomes that occur lie in a set `S` of at most `L`, since
the ring has at most `L` cells (`hL`): `held` vanishes outside `S`, and
`|⟨ψ|held⟩|² ≤ ∑_{ω ∈ S} |ψ_ω|²`.  The count of the missing outcomes, at least `2^N − L`, is
`outcomes_missing`, and that above the ceiling the register does not hold `ψ` is
`random_state_not_held`.  The Porter–Thomas distribution, cited in the paper, gives the right side
its numbers for a random state (`Numerics.porter_thomas_bound`), and with `ψ` a state it is at
most one less what the lightest `|K × Bool| − L` outcomes of `ψ` carry (`overlap_lightest`).  A
product state in
which two or more joint outcomes of the other qubits occur does not meet `hdiff`, and the bound
does not follow for it: with two cells for each label its last string can meet the premise
whatever the register holds (`Conditional.room_holds`).  Sources: Postulate 1's bits as the
possible outcomes, for the last qubit's conditioned outcomes, and no ring with more than `L`
cells; the conditions: `χ` stands for the conditional states of `ψ`, they all differ, and `held`
is a state, its probabilities summing to one. -/
theorem overlap_bound {Cell K T : Type*} [Fintype Cell] [Fintype K] [DecidableEq K]
    [DecidableEq T] (L : ℕ) (held ψ : K × Bool → ℂ) (χ : K → T) (e : Cell → K)
    (b : Cell → Bool) (hL : P1.ring_cells Cell L)
    (hout : P1.outcomes_at_positions
      (fun s v => ∑ k ∈ univ.filter (fun k => χ k = s), ‖held (k, v)‖ ^ 2)
      (fun x => χ (e x)) b)
    (hχ : Condition.state_given ψ χ) (hdiff : Condition.all_differ ψ)
    (hnorm : Condition.normalized held) :
    ∃ S : Finset (K × Bool), S.card ≤ L ∧ (∀ ω, ω ∉ S → held ω = 0) ∧
      ‖∑ ω, (starRingEnd ℂ) (ψ ω) * held ω‖ ^ 2 ≤ ∑ ω ∈ S, ‖ψ ω‖ ^ 2 := by
  have hL' : Fintype.card Cell ≤ L := hL
  have hvanish : ∀ ω, ω ∉ univ.image (fun x => (e x, b x)) → held ω = 0 := by
    rintro ⟨k, v⟩ hω
    by_contra hne
    have hpos : 0 < ∑ j ∈ univ.filter (fun j => χ j = χ k), ‖held (j, v)‖ ^ 2 :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hne) 2)
        (single_le_sum (f := fun j => ‖held (j, v)‖ ^ 2) (fun j _ => sq_nonneg _)
          (mem_filter.2 ⟨mem_univ k, rfl⟩))
    obtain ⟨x, hx, hbx⟩ := hout (χ k) v hpos
    have hk : e x = k := hdiff (e x) k ((hχ (e x) k).1 hx)
    exact hω (mem_image.2 ⟨x, mem_univ x, by rw [hk, hbx]⟩)
  exact ⟨univ.image (fun x => (e x, b x)),
    (card_image_le.trans (by rw [card_univ])).trans hL', hvanish,
    Pairing.overlap_le held ψ _ hvanish (le_of_eq hnorm)⟩

/-- **At least `2^N − L` joint outcomes are missing** (Sec. IV.A: "since at least `2^N − L` of its
joint outcomes are missing").  On the premises of `overlap_bound` but the condition that `held` is a
state: the joint outcomes `ω` to which what the register holds gives the amplitude zero,
`held ω = 0`, number at least the number of all joint outcomes less `L`, stated as
`|K × Bool| ≤ L + #{ω : held ω = 0}` so that no subtraction of natural numbers hides a case.  With
`2^{N−1}` joint outcomes of the other qubits (`Condition.card_outcomes`), the second part is
`2^N ≤ L + #{ω : held ω = 0}`.  The statement does not take `held` to be a state: the count holds
for any `held` that meets the premise.  It does not say which outcomes are missing, nor that `N`
exceeds `log₂L`.  Sources: Postulate 1's bits as the possible outcomes, for the last qubit's
conditioned outcomes, and no ring with more than `L` cells; the conditions: `χ` stands for the
conditional states of `ψ`, they all differ, and the other qubits have `2^{N−1}` joint outcomes. -/
theorem outcomes_missing {Cell K T : Type*} [Fintype Cell] [Fintype K] [DecidableEq K]
    [DecidableEq T] (L N : ℕ) (held ψ : K × Bool → ℂ) (χ : K → T) (e : Cell → K)
    (b : Cell → Bool) (hL : P1.ring_cells Cell L)
    (hout : P1.outcomes_at_positions
      (fun s v => ∑ k ∈ univ.filter (fun k => χ k = s), ‖held (k, v)‖ ^ 2)
      (fun x => χ (e x)) b)
    (hχ : Condition.state_given ψ χ) (hdiff : Condition.all_differ ψ)
    (hK : Condition.card_outcomes K N) :
    Fintype.card (K × Bool) ≤ L + (univ.filter (fun ω => held ω = 0)).card ∧
    2 ^ N ≤ L + (univ.filter (fun ω => held ω = 0)).card := by
  classical
  have hL' : Fintype.card Cell ≤ L := hL
  have hvanish : ∀ ω, ω ∉ univ.image (fun x => (e x, b x)) → held ω = 0 := by
    rintro ⟨k, v⟩ hω
    by_contra hne
    have hpos : 0 < ∑ j ∈ univ.filter (fun j => χ j = χ k), ‖held (j, v)‖ ^ 2 :=
      lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hne) 2)
        (single_le_sum (f := fun j => ‖held (j, v)‖ ^ 2) (fun j _ => sq_nonneg _)
          (mem_filter.2 ⟨mem_univ k, rfl⟩))
    obtain ⟨x, hx, hbx⟩ := hout (χ k) v hpos
    have hk : e x = k := hdiff (e x) k ((hχ (e x) k).1 hx)
    exact hω (mem_image.2 ⟨x, mem_univ x, by rw [hk, hbx]⟩)
  have hsub : univ.filter (fun ω => ¬ held ω = 0) ⊆ univ.image (fun x => (e x, b x)) := by
    intro ω hω
    by_contra hno
    exact (mem_filter.1 hω).2 (hvanish ω hno)
  have hnz : (univ.filter (fun ω => ¬ held ω = 0)).card ≤ L :=
    ((card_le_card hsub).trans card_image_le).trans (by rw [card_univ]; exact hL')
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (K × Bool)))
    (fun ω => held ω = 0)
  rw [card_univ] at hsplit
  have h1 : Fintype.card (K × Bool) ≤ L + (univ.filter (fun ω => held ω = 0)).card := by omega
  refine ⟨h1, le_trans ?_ h1⟩
  have hK' : Fintype.card K = 2 ^ (N - 1) := hK
  rw [Fintype.card_prod, Fintype.card_bool, hK']
  rcases N with _ | n
  · norm_num
  · simp [pow_succ]

/-- **A circuit that calls for a random state above the ceiling does not produce it** (Sec. IV.A: "a
circuit that calls for a random state of more than `log₂L` qubits does not produce it").  On the
premises of `overlap_bound` but the condition that `held` is a state, with every joint outcome
occurring in the state `ψ` that the circuit calls for (`Condition.random_state` for the
probabilities `|ψ (k, v)|²`, as the abstract defines a random state) and `2^{N−1}` joint outcomes of
the other qubits (`Condition.card_outcomes`), with more than `log₂L` qubits, `2^N > L`
(`Condition.pos (2^N − L)`): what the register holds is not `ψ`.  The step of the proof is the bound
on the number of joint outcomes: were `held = ψ`, no joint outcome would be missing, and
`outcomes_missing` would give `2^N ≤ L`.  The statement does not say what the register holds
instead; `overlap_bound` bounds its overlap with `ψ`.  Sources: Postulate 1's bits as the possible
outcomes, for the last qubit's conditioned outcomes, and no ring with more than `L` cells; the
conditions: `χ` stands for the conditional states of `ψ`, they all differ, every joint outcome
occurs in `ψ`, the other qubits have `2^{N−1}` joint outcomes, and `2^N > L`. -/
theorem random_state_not_held {Cell K T : Type*} [Fintype Cell] [Fintype K] [DecidableEq K]
    [DecidableEq T] (L N : ℕ) (held ψ : K × Bool → ℂ) (χ : K → T) (e : Cell → K)
    (b : Cell → Bool) (hL : P1.ring_cells Cell L)
    (hout : P1.outcomes_at_positions
      (fun s v => ∑ k ∈ univ.filter (fun k => χ k = s), ‖held (k, v)‖ ^ 2)
      (fun x => χ (e x)) b)
    (hχ : Condition.state_given ψ χ) (hdiff : Condition.all_differ ψ)
    (hrand : Condition.random_state (fun k v => ‖ψ (k, v)‖ ^ 2))
    (hK : Condition.card_outcomes K N) (habove : Condition.pos ((2 : ℝ) ^ N - (L : ℝ))) :
    held ≠ ψ := by
  classical
  intro hheld
  have hlt : L < 2 ^ N := by
    have h : (L : ℝ) < (2 : ℝ) ^ N := sub_pos.1 habove
    exact_mod_cast h
  obtain ⟨-, h2⟩ := outcomes_missing L N held ψ χ e b hL hout hχ hdiff hK
  have h0 : (univ.filter (fun ω => held ω = 0)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨k, v⟩ - hz
    have hp : 0 < ‖ψ (k, v)‖ ^ 2 := hrand k v
    rw [← hheld, hz, norm_zero] at hp
    norm_num at hp
  rw [h0, add_zero] at h2
  omega

/-- **The overlap is at most one less what the lightest outcomes carry** (Sec. IV.A: "under which
the lightest fraction `f` of the outcomes carries the probability `f + (1 − f) ln(1 − f)`" and
"so the overlap is at most"; Appendix A: "Under the Porter–Thomas distribution the lightest
fraction `f` of the outcomes carries the probability `f + (1 − f) ln(1 − f)`, so the overlap
with the random state is at most").  On the premises and conditions of `overlap_bound`, with
`ψ` a state too, its probabilities `|ψ_ω|²` summing to one (`hψ`).  A set `Q` of lightest
outcomes of `ψ` is one in which each probability is at most each probability outside it.  The
statement: there is such a set `Q` of `|K × Bool| − L` outcomes (`Pairing.exists_lightest`), and
the squared overlap of what the register holds with `ψ` is at most `1 − ∑_{ω ∈ Q} |ψ_ω|²`.
Where `L ≥ |K × Bool|` the set is empty and the bound is one.  `overlap_bound` bounds the overlap
by what `ψ` gives a set `S` of at most `L` outcomes, and `Pairing.sum_le_sub_lightest` bounds
that.  Any two sets of lightest outcomes of one size carry the same weight, so with
`Pairing.lightest_sum_eq` the bound follows for every such set; the statement gives it for one.
Where the other qubits have `2^{N−1}` joint outcomes, `|K × Bool| = 2^N`, and the set
has `2^N − L` outcomes.  The statement does not say what the lightest outcomes carry: the
Porter–Thomas formula `f + (1 − f) ln(1 − f)` is cited in the paper and not derived here, and
`Numerics.porter_thomas_bound` takes it for its figures.  Sources:
Postulate 1's bits as the possible outcomes, for the last qubit's conditioned outcomes, and no
ring with more than `L` cells; the conditions: `χ` stands for the conditional states of `ψ`,
they all differ, and `held` and `ψ` are states, their probabilities summing to one. -/
theorem overlap_lightest {Cell K T : Type*} [Fintype Cell] [Fintype K] [DecidableEq K]
    [DecidableEq T] (L : ℕ) (held ψ : K × Bool → ℂ) (χ : K → T) (e : Cell → K)
    (b : Cell → Bool) (hL : P1.ring_cells Cell L)
    (hout : P1.outcomes_at_positions
      (fun s v => ∑ k ∈ univ.filter (fun k => χ k = s), ‖held (k, v)‖ ^ 2)
      (fun x => χ (e x)) b)
    (hχ : Condition.state_given ψ χ) (hdiff : Condition.all_differ ψ)
    (hnorm : Condition.normalized held) (hψ : Condition.normalized ψ) :
    ∃ Q : Finset (K × Bool), Q.card = Fintype.card (K × Bool) - L ∧
      (∀ ω ∈ Q, ∀ ω' ∉ Q, ‖ψ ω‖ ^ 2 ≤ ‖ψ ω'‖ ^ 2) ∧
      ‖∑ ω, (starRingEnd ℂ) (ψ ω) * held ω‖ ^ 2 ≤ 1 - ∑ ω ∈ Q, ‖ψ ω‖ ^ 2 := by
  obtain ⟨Q, hQc, hQ⟩ := Pairing.exists_lightest (fun ω => ‖ψ ω‖ ^ 2) _ (Nat.sub_le _ L)
  refine ⟨Q, hQc, hQ, ?_⟩
  obtain ⟨S, hS, -, hov⟩ := overlap_bound L held ψ χ e b hL hout hχ hdiff hnorm
  have hSu := S.card_le_univ
  have h := Pairing.sum_le_sub_lightest (fun ω => ‖ψ ω‖ ^ 2) (fun ω => sq_nonneg _) S Q hQ
    (by omega)
  have hψ' : ∑ ω, ‖ψ ω‖ ^ 2 = 1 := hψ
  rw [hψ'] at h
  exact hov.trans h

/-- **The return above the ceiling, and where the register holds the state** (Sec. IV.A: "A
circuit acts on what the register holds as it acts on any state, an input of Sec. III, so the
state returns with at most that fraction of the gate fidelity"; "In quantum mechanics the state
returns to the initial one with the gate fidelity, the probability of a run without error"; and
"Where the register holds such a state, it returns as in quantum mechanics").  The test of
Sec. IV.A runs a circuit and then its inverse.  Without error the inverse `V` takes the state `ψ`
that the circuit calls for back to the initial state `init` and keeps the overlap of every two
states; the gates act on what the register holds, `held`, as on any state; and a run is without
error with the probability `F`, the gate fidelity, so the test returns the initial state with
the probability `ret = F |⟨init|V held⟩|²` (`hgates`).  The overlap of `V held` with the initial
state is the overlap of `held` with `ψ`.  The first part: where every joint outcome has a
conditional state of its own in `ψ`, as in a random state, `ret` is at most `F` times the
probability that `ψ` gives a set `S` of at most `L` outcomes (`overlap_bound`), which is at most
`0.13` at `210` qubits (`Numerics.porter_thomas_bound`).  The second part: where the register
holds the state `ψ` itself and the initial state is a state, the test returns with the
probability `F`, as in quantum mechanics.  Whether the register holds `ψ` the statement does not
say: the premise
`hout`, Postulate 1's possible outcomes for the last qubit's conditioned outcomes, with the
conditional states those of `ψ`, allows it wherever the string has room for them
(`Conditional.room_holds`), and where the conditional states all differ it allows it only for a
`ψ` of at most `L` outcomes, by `overlap_bound`, whose `held` vanishes outside `S`.  Sources:
the gates (quantum mechanics); Postulate 1's bits as the possible outcomes, for the last qubit's
conditioned outcomes, and no ring with more than `L` cells; the conditions: `χ` stands for the
conditional states of `ψ`, and `held` is a state. -/
theorem return_bound {Cell K T : Type*} [Fintype Cell] [Fintype K] [DecidableEq K]
    [DecidableEq T] (L : ℕ) (held ψ init : K × Bool → ℂ) (V : (K × Bool → ℂ) → K × Bool → ℂ)
    (χ : K → T) (e : Cell → K) (b : Cell → Bool) (F ret : ℝ) (hL : P1.ring_cells Cell L)
    (hout : P1.outcomes_at_positions
      (fun s v => ∑ k ∈ univ.filter (fun k => χ k = s), ‖held (k, v)‖ ^ 2)
      (fun x => χ (e x)) b)
    (hχ : Condition.state_given ψ χ) (hnorm : Condition.normalized held)
    (hgates : QM.gates V ψ init held F ret) :
    (Condition.all_differ ψ →
      ∃ S : Finset (K × Bool), S.card ≤ L ∧ ret ≤ F * ∑ ω ∈ S, ‖ψ ω‖ ^ 2) ∧
    (held = ψ → Condition.normalized init → ret = F) := by
  obtain ⟨hkeep, hback, hF, hret⟩ := hgates
  refine ⟨fun hdiff => ?_, fun hheld hinit => ?_⟩
  · obtain ⟨S, hS, -, hov⟩ := overlap_bound L held ψ χ e b hL hout hχ hdiff hnorm
    refine ⟨S, hS, ?_⟩
    rw [hret]
    apply mul_le_mul_of_nonneg_left _ hF
    rw [← hback, hkeep ψ held]
    exact hov
  · have hinit' : ∑ ω, ‖init ω‖ ^ 2 = 1 := hinit
    have hsum : ∑ ω, (starRingEnd ℂ) (init ω) * init ω = ((∑ ω, ‖init ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.conj_mul']
      push_cast
      rfl
    rw [hret, hheld, hback, hsum, hinit']
    simp

/-! ### Sec. III and IV.C–IV.D: the vacuum term, the frame of the law, the pull and the push -/

/-- **Jacobson's step does not see a vacuum energy** (Sec. IV.D: "The zero-point energy of the
fields does not set `Λ`, which enters Einstein's equations as an integration constant").  Add to
the stress tensor a term `c g_ab`, the energy of a vacuum, whatever `c`.  Jacobson's step takes
the stress tensor on null vectors alone, where the term vanishes
(`Einstein.quad_add_smul_eta_of_null`), so the step holds for the new stress tensor as it holds
for the old one: no such term fixes `Λ`, which the equations leave free
(`Einstein.any_constant_model`) and the rings fix (`deSitter_horizon`).  Sources: Jacobson's step
at every point (`Derived`, `jacobson_step`).  It takes the register, the structure `Horizon`, which
carries Postulate 2's clauses on incidence. -/
theorem vacuum_energy_unseen {H : Horizon L} (R : Reg) (η : H.Cell → H.Loop → ℝ)
    (M : Einstein.Spacetime) (c : ℝ) (hcl : Derived.clausius H R η M) :
    Derived.clausius H R η
      { Pt := M.Pt, ric := M.ric, stress := fun p => M.stress p + c • Einstein.eta,
        divStress := M.divStress, ric_symm := M.ric_symm } := by
  intro η₀ hη₀ hall p k hk
  show Einstein.quad (M.ric p) k
    = (2 * R.pi * R.kB / (R.ℏ * R.c * η₀)) * Einstein.quad (M.stress p + c • Einstein.eta) k
  rw [Einstein.quad_add_smul_eta_of_null _ c k hk]
  exact hcl η₀ hη₀ hall p k hk

/-- **`G` and `GΛ` with `s` bits per ring** (Sec. VI: "With `s` bits per ring, Eqs. (G) and
(Lambda) would carry `s ln 2` in place of `ln 2`, so only a change in `s` could change `GΛ`").
With the entropy `s` times one bit for each ring, the count's density is `sη`, and Jacobson's `G`
for that density (`hJ`) with the constant `Λ = 3/R_Λ²` gives `G = c³ℓ_c²/(πℏ s ln 2)` and
`GΛ = 12πc³/(ℏL² s ln 2)`; the cell and `L` follow (`cell_and_L_bits`).  Sources: Jacobson's
step for any density, and the constant (`Derived`); the condition `s > 0`. -/
theorem G_Lambda_bits (R : Reg) (G Λ s : ℝ) (hs : Condition.pos s)
    (hJ : Derived.jacobson_G_density R G (s * R.η)) (hdS : Derived.deSitter_horizon R G Λ) :
    G = R.c ^ 3 * R.ℓc ^ 2 / (R.pi * R.ℏ * (s * R.ln2)) ∧
    G * Λ = 12 * R.pi * R.c ^ 3 / (R.ℏ * R.L ^ 2 * (s * R.ln2)) := by
  reg_facts R
  have hs' : (0 : ℝ) < s := hs
  have hs0 := hs'.ne'
  have hJ' : G = R.c ^ 3 * R.kB / (4 * R.ℏ * (s * R.η)) := hJ
  have hΛ := (R.deSitter G Λ).1 hdS
  have hG : G = R.c ^ 3 * R.ℓc ^ 2 / (R.pi * R.ℏ * (s * R.ln2)) := by
    rw [hJ', R.eta_eq]
    field_simp
  refine ⟨hG, ?_⟩
  rw [hG, hΛ]
  unfold Reg.RL
  field_simp
  ring

/-- **The cell and `L` with `s` bits per ring** (Sec. V: "With `s` bits of entropy per ring in
place of one, Eq. (cell) carries `s ln 2` and `log₂L` falls by `½ log₂ s`"; Appendix A: "With `s`
bits of entropy per ring, `ℓ_c = √(π s ln 2) ℓ_P` and `L = L_cos/√s`").  On the hypotheses of
`G_Lambda_bits`, which gives `G = c³ℓ_c²/(πℏ s ln 2)` and `GΛ = 12πc³/(ℏL² s ln 2)`.  The first
part: `ℓ_c = √(π s ln 2) ℓ_P`, with the Planck length `ℓ_P = √(ℏG/c³)` (`Reg.ℓP`).  The second:
`L = √(12πc³/(ℏGΛ ln 2))/√s`, the value at one bit over `√s`.  The third: `log₂L`, written
`ln L/ln 2` with the chain's `ln 2`, is the value at one bit less `½ log₂ s`.  `G > 0` and
`Λ > 0` follow from the hypotheses.  The value at one bit is written in `G` and `Λ` of the
register with `s` bits; the statement does not compare two registers, nor give the figure
`L_cos` or the range of `s`, which `Numerics.ceiling_entropy_range` certifies.  Sources:
Jacobson's step for any density, and the constant (`Derived`); the condition `s > 0`. -/
theorem cell_and_L_bits (R : Reg) (G Λ s : ℝ) (hs : Condition.pos s)
    (hJ : Derived.jacobson_G_density R G (s * R.η)) (hdS : Derived.deSitter_horizon R G Λ) :
    R.ℓc = Real.sqrt (R.pi * s * R.ln2) * R.ℓP G ∧
    R.L = Real.sqrt (12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2)) / Real.sqrt s ∧
    Real.log R.L / R.ln2 =
      Real.log (Real.sqrt (12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2))) / R.ln2
        - 1 / 2 * (Real.log s / R.ln2) := by
  reg_facts R
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨hG, hGΛ⟩ := G_Lambda_bits R G Λ s hs hJ hdS
  have hGp : 0 < G := by rw [hG]; positivity
  have hΛ : 0 < Λ := by rw [(R.deSitter G Λ).1 hdS]; have := R.RL_pos; positivity
  have hX : 0 < 12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2) := by positivity
  have hL2 : R.L ^ 2 = 12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2) / s := by
    have h := hGΛ
    field_simp at h ⊢
    linarith
  have hLeq : R.L = Real.sqrt (12 * R.pi * R.c ^ 3 / (R.ℏ * G * Λ * R.ln2)) / Real.sqrt s := by
    rw [← Real.sqrt_div' _ hs'.le, ← hL2, Real.sqrt_sq R.L_pos.le]
  refine ⟨?_, hLeq, ?_⟩
  · have hsq : R.ℓc ^ 2 = R.pi * s * R.ln2 * (R.ℏ * G / R.c ^ 3) := by
      rw [hG]; field_simp
    rw [Reg.ℓP, ← Real.sqrt_mul (by positivity), ← hsq, Real.sqrt_sq R.ℓc_pos.le]
  · rw [hLeq, Real.log_div (Real.sqrt_pos.2 hX).ne' (Real.sqrt_pos.2 hs').ne',
      Real.log_sqrt hs'.le]
    ring

/-- **The frame of the law** (Sec. IV.C: "an Unruh temperature is that of a proper acceleration:
the acceleration of an observer held at rest relative to the body, against local free fall.  In
the manifold a uniform external field, such as the Galaxy's across the solar system, is a common
acceleration of the body and of local free fall at the place of every such observer.  So it
changes no proper acceleration, and hence neither the sphere's temperature nor the share"; then
Eq. (law) "therefore holds in the body's freely falling frame as for an isolated body, and of an
external field only its tide, the variation across the sphere, enters").  The law reads proper
accelerations alone.  `g x` is the acceleration of free fall at the observer's place `x` and `ab`
the body's acceleration; `g' x` and `ab'` are the two in a second situation, with an external
field.  An observer held at rest relative to the body has the body's acceleration, so his proper
acceleration, against local free fall, is `ap = ab − g x` in the first situation and
`ap' = ab' − g' x` in the second (`hap`, `hap'`), with the magnitudes `a` and `a'`.  The first
part restates the definition: free fall at `x`, relative to the body, is `−ap`, and for a body at
rest, unaccelerated (Sec. II), `ap = −g x`.  The second part: the field changes the proper
acceleration by the difference between what it does to the body and what it does to free fall at
`x`.  The third part: the proper acceleration is unchanged exactly where the field is a common
acceleration of the body and of free fall at `x`, the uniform field of
`Condition.carried_alike`.  The fourth part: under such a field the magnitude is unchanged, and
so are the temperature of the sphere there, which is the Unruh temperature of that acceleration
(`I1a`, `I1a'`), and the share `b = g_N/a` of the strings that carry the body's information
(`hb`, `hb'`); and Eq. (law), which holds for the proper acceleration without the field
(`hlaw`), holds for the proper acceleration with it: the law stands in the body's freely falling
frame as in no external field ("For a test body in the field of a mass the law stands, with no
external-field effect").  That the field of a given source is a common acceleration of the body
and of free fall across the sphere is the condition; the files do not derive it.  The first
three parts are kinematics and take no premise of a source.  Sources: the law and `a = g_N/b`
(`Derived`, `galactic_law`, `carriers_share`); the thermal horizons of the accelerations
(thermodynamics); the conditions: the proper accelerations, `g_N > 0`. -/
theorem frame_of_law (R : Reg) (g g' : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x ab ab' ap ap' : Fin 3 → ℝ) (a a' T T' gN b b' : ℝ) (hgN : Condition.pos gN)
    (hap : Condition.proper_acceleration g x ab ap a)
    (hap' : Condition.proper_acceleration g' x ab' ap' a')
    (I1a : Thermo.horizon_thermal R a T) (I1a' : Thermo.horizon_thermal R a' T')
    (hb : Derived.share_acceleration a gN b) (hb' : Derived.share_acceleration a' gN b')
    (hlaw : Derived.galactic_law R a gN) :
    (g x - ab = -ap ∧ (Condition.at_rest ab → ap = -g x)) ∧
    ap' - ap = (ab' - ab) - (g' x - g x) ∧
    (Condition.carried_alike g g' x ab ab' ↔ ap' = ap) ∧
    (Condition.carried_alike g g' x ab ab' →
      a' = a ∧ T' = T ∧ b' = b ∧ Derived.galactic_law R a' gN) := by
  obtain ⟨hp, ha⟩ := hap
  obtain ⟨hp', ha'⟩ := hap'
  have htide : ap' - ap = (ab' - ab) - (g' x - g x) := by
    rw [hp', hp]
    abel
  have hiff : Condition.carried_alike g g' x ab ab' ↔ ap' = ap := by
    constructor
    · intro hunif
      have hunif' : ab' - ab = g' x - g x := hunif
      have h := htide
      rw [hunif', sub_self] at h
      exact sub_eq_zero.1 h
    · intro hsame
      show ab' - ab = g' x - g x
      have h := htide
      rw [hsame, sub_self] at h
      exact sub_eq_zero.1 h.symm
  refine ⟨⟨by rw [hp]; abel, fun h0 => ?_⟩, htide, hiff, fun hunif => ?_⟩
  · have h0' : ab = 0 := h0
    rw [hp, h0', zero_sub]
  · have hsame : ap' = ap := hiff.1 hunif
    have haa : a' = a := by rw [ha', ha, hsame]
    refine ⟨haa, ?_, ?_, ?_⟩
    · have h1 : R.kB * T = R.ℏ / (R.La a * R.tc) := I1a
      have h2 : R.kB * T' = R.ℏ / (R.La a' * R.tc) := I1a'
      rw [haa] at h2
      exact mul_left_cancel₀ R.kB_pos.ne' (h2.trans h1.symm)
    · have h1 : a = gN / b := hb
      have h2 : a' = gN / b' := hb'
      have hg0 : gN ≠ 0 := (show (0 : ℝ) < gN from hgN).ne'
      rw [haa, h1, div_eq_mul_inv, div_eq_mul_inv] at h2
      exact (inv_inj.1 (mul_left_cancel₀ hg0 h2)).symm
    · rw [haa]
      exact hlaw

/-- **The pull of Eq. (law) and the push** (Sec. IV.C: Eq. (law) is the pull of the mass, and
"the push of the vacuum (Sec. IV.D) is to be subtracted, and it meets the pull only far beyond any
galaxy").  The acceleration `a` of Eq. (law) (`hlaw`) is at least Newton's pull `GM/r²`.  So the
field with the pull of Eq. (law), `a − c²r/R_Λ²`, the pull less the push, is at least the field
of the solution, and it is positive, toward the mass, at every radius inside the radius
`r_z³ = GMR_Λ²/c²` at which the push would balance Newton's pull (`zero_gravity`): the push meets
the pull of Eq. (law) only beyond `r_z`, which is `1.1` Mpc for a galaxy of `10¹² M☉`
(`Numerics.zero_gravity_radius`); where `h ≤ 1/2` at `r_z`, the pull there and beyond is that of
Eq. (deep) (`pull_at_balance`, `pull_beyond_balance`).  Sources: the law, `G` and the constant
(`Derived`); the conditions `M > 0`, `r > 0`. -/
theorem pull_and_push (R : Reg) (G M Λ r a : ℝ) (hM : Condition.pos M) (hr : Condition.pos r)
    (hJ : Derived.jacobson_G R G) (hdS : Derived.deSitter_horizon R G Λ)
    (hlaw : Derived.galactic_law R a (G * M / r ^ 2)) :
    G * M / r ^ 2 ≤ a ∧ R.gSdS G M Λ r ≤ a - R.c ^ 2 * r / R.RL ^ 2 ∧
    (r ^ 3 < G * M * R.RL ^ 2 / R.c ^ 2 → 0 < a - R.c ^ 2 * r / R.RL ^ 2) := by
  reg_facts R
  have hr' : (0 : ℝ) < r := hr
  have hM' : (0 : ℝ) < M := hM
  have hRL := R.RL_pos
  have hG0 : 0 < G := by rw [(R.G_eq G hJ).1]; positivity
  have hgN : 0 < G * M / r ^ 2 := by positivity
  have hh : 0 < Real.sqrt (G * M / r ^ 2 / R.a0) := Real.sqrt_pos.2 (div_pos hgN R.a0_pos)
  have hb1 : Real.exp (-Real.sqrt (G * M / r ^ 2 / R.a0)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hb0 : 0 < 1 - Real.exp (-Real.sqrt (G * M / r ^ 2 / R.a0)) := by linarith
  have hble : 1 - Real.exp (-Real.sqrt (G * M / r ^ 2 / R.a0)) ≤ 1 := by
    linarith [Real.exp_pos (-Real.sqrt (G * M / r ^ 2 / R.a0))]
  have hlaw' : a = G * M / r ^ 2 / (1 - Real.exp (-Real.sqrt (G * M / r ^ 2 / R.a0))) := hlaw
  have hpull : G * M / r ^ 2 ≤ a := by
    rw [hlaw', le_div_iff₀ hb0]
    nlinarith
  have hfield := (R.push G M Λ r hr' hJ hdS).1
  refine ⟨hpull, by rw [hfield]; linarith, fun hz => ?_⟩
  have hpush : R.c ^ 2 * r / R.RL ^ 2 < G * M / r ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : r ^ 3 * R.c ^ 2 < G * M * R.RL ^ 2 := by
      rwa [lt_div_iff₀ (by positivity)] at hz
    nlinarith
  linarith

/-- **Milgrom's simple interpolating function against the law** (Sec. IV.C: "Other functions fit
the data too; Milgrom's simple interpolating function differs from Eq. (law) by at most `5%` at
every acceleration").  With the scale `a₀` of the law in both, the acceleration that the simple
function `μ(x) = x/(1 + x)` gives for Newton's field `g_N`, the positive root of
`a μ(a/a₀) = g_N` (`Interpolation.simple`), is at least the acceleration `a` of Eq. (law)
(`hlaw`) and at most `21/20` of it, at every `g_N > 0`.  The first two parts state that the simple
function's acceleration is that root and take no premise.  Sources: the law (`Derived`,
`galactic_law`); the condition `g_N > 0`. -/
theorem simple_interpolation (R : Reg) (a gN : ℝ) (hgN : Condition.pos gN)
    (hlaw : Derived.galactic_law R a gN) :
    0 < Interpolation.simple R.a0 gN ∧
    Interpolation.simple R.a0 gN *
      ((Interpolation.simple R.a0 gN / R.a0) / (1 + Interpolation.simple R.a0 gN / R.a0)) = gN ∧
    a ≤ Interpolation.simple R.a0 gN ∧ Interpolation.simple R.a0 gN ≤ 21 / 20 * a := by
  have hlaw' : a = gN / (1 - Real.exp (-Real.sqrt (gN / R.a0))) := hlaw
  obtain ⟨h1, h2⟩ := Interpolation.simple_within R.a0 gN R.a0_pos hgN
  obtain ⟨h3, h4⟩ := Interpolation.simple_root R.a0 gN R.a0_pos hgN
  rw [hlaw']
  exact ⟨h3, h4, h1, h2⟩

end Register.Main

#premises Register.Main.count Register.Main.symmetry_of_space Register.Main.horizon_entropy
  Register.Main.jacobson_step
  Register.Main.jacobson_G_density
  Register.Main.jacobson_G
  Register.Main.jacobson_G_exact Register.Main.G_leading_order
  Register.Main.chain Register.Main.deSitter_horizon Register.Main.cell_from_G
  Register.Main.entropy_quarter Register.Main.newton Register.Main.entropy_removed Register.Main.entropy_removed_sphere
  Register.Main.entropy_removed_leading_order
  Register.Main.G_Lambda Register.Main.vacuum_density Register.Main.komar_misner_sharp
  Register.Main.black_hole_quarter Register.Main.string_energy Register.Main.vacuum_share
  Register.Main.horizon_quarter Register.Main.temperature_floor Register.Main.temperature_near_body
  Register.Main.equation_of_state
  Register.Main.ceiling Register.Main.ceiling_from_G_Lambda Register.Main.einstein
  Register.Main.matter_geodesic Register.Main.light_rays Register.Main.rotation_curve
  Register.Main.schwarzschild_deSitter Register.Main.lambda_with_mass Register.Main.horizon_drawn_in
  Register.Main.black_hole_circle
  Register.Main.register_in_band
  Register.Main.register_finite Register.Main.register_even Register.Main.ring_through_two_cells
  Register.Main.projective_plane Register.Main.plane_symmetries Register.Main.rings_cross_horizon
  Register.Main.opposite_halfway Register.Main.string_one_bit
  Register.Main.area_in_cells Register.Main.L_from_horizon
  Register.Main.temperature_in_cells Register.Main.newton_in_cells Register.Main.quarter_any_count
  Register.Main.G_mul_eta Register.Main.komar_mass
  Register.Main.ceiling_in_step Register.Main.ceiling_logical Register.Main.one_cell_block
  Register.Main.coding_step Register.Main.repetition_code Register.Main.line_code
  Register.Main.massive_horizon Register.Main.black_hole_horizon
  Register.Main.temperature_led Register.Main.carriers_share Register.Main.share_at_pull
  Register.Main.newton_on_solution Register.Main.share_on_solution Register.Main.share_amplitude
  Register.Main.share_leading_order Register.Main.fill_fraction
  Register.Main.carriers_exact Register.Main.phase_under_tick Register.Main.slip_against_body
  Register.Main.phase_against_body
  Register.Main.carriers_leading_order
  Register.Main.galactic_law Register.Main.law_bounds Register.Main.law_whole_bits
  Register.Main.near_limit Register.Main.carriers_near Register.Main.departure_falls
  Register.Main.departure_inward Register.Main.deep_limit
  Register.Main.tully_fisher Register.Main.tully_fisher_bound Register.Main.tully_fisher_limit
  Register.Main.classical_share Register.Main.classical_share_far
  Register.Main.scale_mean
  Register.Main.scale
  Register.Main.push Register.Main.zero_gravity Register.Main.horizon_limit_ratio
  Register.Main.pull_at_balance Register.Main.pull_beyond_balance
  Register.Main.hubble Register.Main.G_drift
  Register.Main.constants_in_time Register.Main.G_constant_iff Register.Main.lambda_rate
  Register.Main.density_rate Register.Main.w_bound
  Register.Main.gibbs Register.Main.sphere_strings
  Register.Main.observer_count Register.Main.observer_rings Register.Main.sphere_entropy
  Register.Main.sphere_areal_radius
  Register.Main.first_law_extended Register.Main.block_fraction Register.Main.surface_code
  Register.Main.ring_one_string Register.Main.lap Register.Main.bits_move Register.Main.cell_reads
  Register.Main.state_in_step Register.Main.no_first_cell
  Register.Main.no_count_from_cell Register.Main.numbering_start
  Register.Main.two_senses
  Register.Main.no_law_fixes_sense Register.Main.free_tick_hidden Register.Main.free_tick_factor
  Register.Main.bit_kept
  Register.Main.joint_frequency Register.Main.product_state Register.Main.strings_in_step
  Register.Main.overlap_bound Register.Main.outcomes_missing Register.Main.random_state_not_held
  Register.Main.overlap_lightest
  Register.Main.return_bound Register.Main.vacuum_energy_unseen
  Register.Main.G_Lambda_bits Register.Main.cell_and_L_bits
  Register.Main.frame_of_law Register.Main.pull_and_push
  Register.Main.simple_interpolation
