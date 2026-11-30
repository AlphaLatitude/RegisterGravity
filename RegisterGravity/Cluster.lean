import RegisterGravity.Conditional
import RegisterGravity.Weighting
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A linear cluster state with one layer of rotations (Sec. IV.A)

The paper's Sec. IV.A derives that a linear cluster state followed by one layer of generic
single-qubit rotations reaches the ceiling as a random state does: with the first `N − 1` qubits
measured in the computational basis, the ratio of the last qubit's two amplitudes is

  `r_N = (1 − t r_{N−1}) / (1 + t r_{N−1})`,

where `r_{N−1}` is the same ratio for qubit `N − 1` given the outcomes before it, and `t` is one
of two numbers, `t₀` or `−1/conj t₀`, fixed by the rotation of qubit `N − 1` and its outcome.  The
recursion is the paper's derivation from `|C_N⟩ = (|C_{N−1}⟩|0⟩ + Z_{N−1}|C_{N−1}⟩|1⟩)/√2`.  This
file states it as the map `moebius` and proves what the paper claims of it, and the statements
below derive it.  The sign of the line of `N` qubits is that of the first `N − 1` times `−1` where
the last two both read `−1` (`lineSign_snoc`, with `lineSign_eq_clusterSign` the tree's
`Conditional.clusterSign`), so the amplitudes of the state with the first `N − 1` qubits rotated
follow `amp_succ_true` and `amp_succ_false`, and their ratio follows `moebius` (`ratio_succ`)
with `t₀` for the outcome `1` and `tOne t₀` for the outcome `−1` (`tOf_false`).  For generic
rotations the ratios of the `2^(N−1)` joint outcomes are the values of `chain` (`image_ratio`),
all amplitudes are nonzero (`amp_pos`), and the conditional states all differ (`amp_all_differ`),
also after a rotation of the last qubit with nonzero determinant (`rotated_all_differ`), whose
amplitudes are nonzero where `V v 1 + V v (−1) · z ≠ 0` on the values of `chain`
(`rotated_amp_pos`), as a unitary that is generic there gives (`generic_last`).  With
the factor `2^{−N/2}` and every rotation unitary and generic, the state meets
`Condition.all_differ` and `Condition.random_state` and is normalized
(`cluster_state_conditions`), and such rotations exist at every number of qubits
(`generic_unitaries_exist`, `cluster_state_exists`).  What the paper claims of the maps:

* each map is one to one where it is defined (`moebius_injOn`);
* the two maps give one value only from two earlier values in the ratio `t₀/t₁ = −|t₀|²`
  (`moebius_collision`, `ratio_eq_neg_normSq`), a negative real number;
* so a step doubles the number of distinct values when `t₀` avoids finitely many conditions
  (`step_card`), and every value stays away from `0` (`step_ne_zero`), the probability of the
  last qubit's outcome strictly between `0` and `1`;
* hence `N − 1` such steps from `r₁ = 1` give `2^(N−1)` distinct nonzero values (`chain_card`):
  the last qubit has a different conditional state, with a probability strictly between `0` and
  `1`, for each joint outcome of the `N − 1` measured qubits.  That every such probability lies
  strictly between `0` and `1` is what `Capacity.lean`'s `ceiling_by_outcome` asks of a state that
  the ceiling binds; the different conditional states are what sets the state apart from a product
  state.

For the rotations of unit quaternions, in the unit sphere's measure, almost every layer is generic.
The numbers that fail a step on a set of nonzero values lie on finitely many points and circles, of
Lebesgue measure zero (`nongeneric_null`).  For any measurable family of matrices whose failures of
a step have measure zero, the tuples whose numbers are not a generic chain have measure zero in the
product measure, by Fubini's theorem (`genericChain_null`).  The rotation of a unit quaternion
`q = a + b j` is the special unitary matrix with rows `(a, b)` and `(−conj b, conj a)`
(`quatRotation`, `quatRotation_specialUnitary`), whose number is `b / a`; composing with a fixed
rotation keeps the measure of the rotations (`quatRotation_invariant`), and every unitary is a phase
times such a rotation, with its numbers (`unitary_eq_phase_quatRotation`).  In the unit sphere's
measure of the quaternions, a Haar measure of the group of unit quaternions
(`Weighting.toSphere_isHaarMeasure`), the rotations that fail a step have measure zero
(`nongeneric_rotation_null`), the layers of rotations that are not generic have measure zero
(`nongeneric_layer_null`), and almost every layer gives a state with the three conditions
(`cluster_state_ae`).  No measure on the phases or on the full unitary group is stated.
-/

open Finset ComplexConjugate

namespace Register.Cluster

/-- The map of one measured qubit on the amplitude ratio of the next: `z ↦ (1 − t z)/(1 + t z)`. -/
noncomputable def moebius (t z : ℂ) : ℂ := (1 - t * z) / (1 + t * z)

/-- The second number of a rotation, `t₁ = −1/conj t₀`: the ratio within the second row of a
unitary, where `t₀` is that within the first (`tOf_false`). -/
noncomputable def tOne (t₀ : ℂ) : ℂ := -1 / conj t₀

lemma tOne_ne_zero {t₀ : ℂ} (h : t₀ ≠ 0) : tOne t₀ ≠ 0 := by
  unfold tOne
  have : conj t₀ ≠ 0 := by
    intro h'
    apply h
    simpa using congrArg conj h'
  exact div_ne_zero (by norm_num) this

/-- `t₀ / t₁ = −|t₀|²`: the collision ratio is a negative real number. -/
lemma ratio_eq_neg_normSq (t₀ : ℂ) : t₀ / tOne t₀ = -(Complex.normSq t₀ : ℂ) := by
  unfold tOne
  rw [div_div_eq_mul_div, div_neg, div_one, Complex.mul_conj]

/-- The map is one to one on the values where its denominator does not vanish. -/
lemma moebius_injOn (t : ℂ) (ht : t ≠ 0) :
    Set.InjOn (moebius t) {z | 1 + t * z ≠ 0} := by
  intro z hz w hw hzw
  have hz' : 1 + t * z ≠ 0 := hz
  have hw' : 1 + t * w ≠ 0 := hw
  unfold moebius at hzw
  rw [div_eq_div_iff hz' hw'] at hzw
  have : t * (w - z) = 0 := by linear_combination hzw / 2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h ht
  · linear_combination -h

/-- Two steps collide, `M_{t₀} z = M_{t₁} z'`, only if `z' = (t₀/t₁) z`. -/
lemma moebius_collision (t₀ t₁ z z' : ℂ) (h₁ : 1 + t₀ * z ≠ 0) (h₂ : 1 + t₁ * z' ≠ 0)
    (ht₁ : t₁ ≠ 0) (h : moebius t₀ z = moebius t₁ z') : z' = t₀ / t₁ * z := by
  unfold moebius at h
  rw [div_eq_div_iff h₁ h₂] at h
  have : t₁ * z' = t₀ * z := by linear_combination h / 2
  rw [div_mul_eq_mul_div, eq_div_iff ht₁]
  linear_combination this

/-- A value stays away from `0` unless `z = 1/t`, and away from `∞` unless `z = −1/t`. -/
lemma moebius_ne_zero (t z : ℂ) (hnum : 1 - t * z ≠ 0) (hden : 1 + t * z ≠ 0) :
    moebius t z ≠ 0 := by
  unfold moebius
  exact div_ne_zero hnum hden

/-- The conditions a step asks of `t₀` on a finite set `S` of earlier values: no denominator or
numerator of either map vanishes on `S`, and no two values of `S` are in the ratio `t₀/t₁`.
Each of the first four excludes one value of `t₀` for each nonzero element of `S`, and the last
excludes, for each pair, one value of `|t₀|²`, a circle of `t₀`: for a set `S` without `0` what is
excluded has Lebesgue measure zero (`nongeneric_null`), and the unit quaternions whose rotation's
number is excluded have measure zero in the unit sphere's measure (`nongeneric_rotation_null`); that
the layers of rotations which fail a step have measure zero (`nongeneric_layer_null`) is what the
paper's "generic rotations" means. -/
structure Generic (t₀ : ℂ) (S : Finset ℂ) : Prop where
  /-- the rotation is not the identity's column, `t₀ ≠ 0` -/
  ne : t₀ ≠ 0
  /-- the first map's denominator does not vanish on `S` -/
  den₀ : ∀ z ∈ S, 1 + t₀ * z ≠ 0
  /-- the first map's numerator does not vanish on `S` -/
  num₀ : ∀ z ∈ S, 1 - t₀ * z ≠ 0
  /-- the second map's denominator does not vanish on `S` -/
  den₁ : ∀ z ∈ S, 1 + tOne t₀ * z ≠ 0
  /-- the second map's numerator does not vanish on `S` -/
  num₁ : ∀ z ∈ S, 1 - tOne t₀ * z ≠ 0
  /-- no two values of `S` are in the collision ratio `t₀/t₁ = −|t₀|²` -/
  noCollision : ∀ z ∈ S, ∀ z' ∈ S, z' ≠ t₀ / tOne t₀ * z

/-- One measured qubit: the values after the step, one for each earlier value and each outcome. -/
noncomputable def step (t₀ : ℂ) (S : Finset ℂ) : Finset ℂ :=
  S.image (moebius t₀) ∪ S.image (moebius (tOne t₀))

/-- Every value after a generic step is nonzero. -/
lemma step_ne_zero {t₀ : ℂ} {S : Finset ℂ} (hg : Generic t₀ S) : ∀ w ∈ step t₀ S, w ≠ 0 := by
  intro w hw
  unfold step at hw
  rcases Finset.mem_union.mp hw with h | h
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    exact moebius_ne_zero _ _ (hg.num₀ z hz) (hg.den₀ z hz)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    exact moebius_ne_zero _ _ (hg.num₁ z hz) (hg.den₁ z hz)

/-- **A generic step doubles the number of distinct values** (Sec. IV.A). -/
lemma step_card {t₀ : ℂ} {S : Finset ℂ} (hg : Generic t₀ S) : (step t₀ S).card = 2 * S.card := by
  unfold step
  have h₀ : (S.image (moebius t₀)).card = S.card :=
    Finset.card_image_of_injOn
      (fun z hz w hw h => moebius_injOn t₀ hg.ne (hg.den₀ z hz) (hg.den₀ w hw) h)
  have h₁ : (S.image (moebius (tOne t₀))).card = S.card :=
    Finset.card_image_of_injOn
      (fun z hz w hw h => moebius_injOn _ (tOne_ne_zero hg.ne) (hg.den₁ z hz) (hg.den₁ w hw) h)
  have hdisj : Disjoint (S.image (moebius t₀)) (S.image (moebius (tOne t₀))) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z', hz', hzz'⟩ := Finset.mem_image.mp hw'
    have := moebius_collision t₀ (tOne t₀) z z' (hg.den₀ z hz) (hg.den₁ z' hz')
      (tOne_ne_zero hg.ne) hzz'.symm
    exact hg.noCollision z hz z' hz' this
  rw [Finset.card_union_of_disjoint hdisj, h₀, h₁]
  ring

/-- `n` generic steps from `r₁ = 1`: the values after step `k` are those of `step` applied `k`
times, each step with its own `t₀`. -/
noncomputable def chain : (ts : List ℂ) → Finset ℂ
  | [] => {1}
  | t :: ts => step t (chain ts)

/-- A list of rotations is generic when each step is generic on the values before it. -/
def GenericChain : (ts : List ℂ) → Prop
  | [] => True
  | t :: ts => Generic t (chain ts) ∧ GenericChain ts

/-- **The paper's claim** (Sec. IV.A): `n` generic steps give `2^n` distinct values, all nonzero,
so the last qubit has a different conditional state, with a probability strictly between `0` and
`1`, for each of the `2^n` joint outcomes of the `n` measured qubits. -/
theorem chain_card : ∀ (ts : List ℂ), GenericChain ts →
    (chain ts).card = 2 ^ ts.length ∧ ∀ w ∈ chain ts, w ≠ 0
  | [], _ => by
      refine ⟨by simp [chain], ?_⟩
      intro w hw
      simp [chain] at hw
      subst hw
      norm_num
  | t :: ts, h => by
      obtain ⟨hg, hrest⟩ := h
      obtain ⟨hcard, _⟩ := chain_card ts hrest
      refine ⟨?_, step_ne_zero hg⟩
      simp only [chain, List.length_cons]
      rw [step_card hg, hcard]
      ring


/-- **The sign of a line of qubits** (Sec. IV.A: "a linear cluster state of `N` qubits").  The
sign of the linear cluster state of `n + 1` qubits at the reading `x`, with `true` the outcome `1`
and `false` the outcome `−1`: a factor `−1` for each pair of neighbors `i`, `i + 1` that both read
`−1`.  It is the tree's `Conditional.clusterSign` of the line (`lineSign_eq_clusterSign`). -/
def lineSign (n : ℕ) (x : Fin (n + 1) → Bool) : ℤ :=
  ∏ i : Fin n, if x i.castSucc = false ∧ x i.succ = false then -1 else 1

/-- **The sign of the line is the tree's cluster state** (Sec. IV.A: "a linear cluster state of
`N` qubits").  `lineSign n x` is `Conditional.clusterSign` of the graph whose neighbors are the
qubits `j` and `k` with `j + 1 = k`, at every reading `x`.  The statement is about the sign alone;
the amplitude of the cluster state is `2^{−(n+1)/2}` times it. -/
theorem lineSign_eq_clusterSign (n : ℕ) (x : Fin (n + 1) → Bool) :
    lineSign n x = Conditional.clusterSign (fun j k : Fin (n + 1) => j.val + 1 = k.val) x := by
  rw [Conditional.clusterSign_eq, Fin.prod_univ_succ]
  have h0 : univ.filter (fun j : Fin (n + 1) => j < 0 ∧ j.val + 1 = (0 : Fin (n + 1)).val)
      = ∅ := by
    ext j; simp
  have hs : ∀ i : Fin n, univ.filter (fun j : Fin (n + 1) => j < i.succ ∧ j.val + 1 = i.succ.val)
      = {i.castSucc} := by
    intro i; ext j; simp [Fin.ext_iff, Fin.lt_def]; omega
  rw [h0, prod_empty, one_mul]
  unfold lineSign
  refine prod_congr rfl fun i _ => ?_
  rw [hs i, prod_singleton]

/-- **The paper's decomposition of the line** (Sec. IV.A: "In the last qubit the cluster state is
`(|C_{N−1}⟩|0⟩ + Z_{N−1}|C_{N−1}⟩|1⟩)/√2`, with `C_{N−1}` the cluster
of the first `N − 1` qubits").  The sign of the line of `n + 2` qubits at the reading `x` followed
by the bit `w` of the last qubit is the sign of the line of `n + 1` qubits at `x`, times `−1` where
the last two bits both read `−1`: the factor `Z_{N−1}` that the last qubit's bit `−1` puts on
qubit `N − 1`.  The statement does not carry the normalization `1/√2`. -/
theorem lineSign_snoc (n : ℕ) (x : Fin (n + 1) → Bool) (w : Bool) :
    lineSign (n + 1) (Fin.snoc (α := fun _ => Bool) x w)
      = lineSign n x * (if x (Fin.last n) = false ∧ w = false then -1 else 1) := by
  unfold lineSign
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    have h : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · simp

/-- **The amplitudes of the rotated cluster state** (Sec. IV.A: "Rotate each qubit of a linear
cluster state of `N` qubits by a generic single-qubit unitary, and measure the first `N − 1` in the
computational basis").  The first `n` qubits of the linear cluster state of `n + 1` qubits are
rotated: `U i y x` is the amplitude that the rotated qubit `i` shows the outcome `y` when it read
`x` before the rotation (`true` the outcome `1`, `false` the outcome `−1`).  `amp n U y w` is the
amplitude that the first `n` qubits show the outcomes `y` while the last qubit, not yet rotated,
reads `w`, without the common factor `2^{−(n+1)/2}` of the cluster state.  Its own rotation is
taken up in `rotated_all_differ` and `rotated_amp_pos`.  The definition does not ask that `U i` be
unitary. -/
noncomputable def amp (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (y : Fin n → Bool) (w : Bool) : ℂ :=
  ∑ x : Fin n → Bool,
    (∏ i, U i (y i) (x i)) * (lineSign n (Fin.snoc (α := fun _ => Bool) x w) : ℂ)

/-- with no measured qubit the amplitude of the last qubit is `1` at either bit -/
lemma amp_zero (U : Fin 0 → Bool → Bool → ℂ) (y : Fin 0 → Bool) (w : Bool) : amp 0 U y w = 1 := by
  simp [amp, lineSign]

/-- the recursion of the amplitudes at either bit `w`, the sign `if w` being the factor `Z` -/
lemma amp_succ (n : ℕ) (U : Fin (n + 1) → Bool → Bool → ℂ) (y : Fin (n + 1) → Bool) (w : Bool) :
    amp (n + 1) U y w
      = U (Fin.last n) (y (Fin.last n)) true
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true
        + (if w then 1 else -1) * U (Fin.last n) (y (Fin.last n)) false
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) false := by
  unfold amp
  have hx : ∀ (a : Bool) (x : Fin n → Bool),
      (Fin.snocEquiv (fun _ => Bool)) (a, x) = Fin.snoc (α := fun _ => Bool) x a := by
    intro a x; rfl
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hx, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, lineSign_snoc,
    mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun x _ => ?_) <;>
    cases w <;> simp <;> ring

/-- **The recursion of the amplitudes** at the bit `1` of the last qubit (Sec. IV.A: "In the last
qubit the cluster state is `(|C_{N−1}⟩|0⟩ + Z_{N−1}|C_{N−1}⟩|1⟩)/√2`,
with `C_{N−1}` the cluster of the first `N − 1` qubits").  With `n + 1` measured qubits, the newly
measured one the last of them, the amplitude at the bit `1` of the last qubit is
`U y 1 · amp(1) + U y (−1) · amp(−1)`, where `U` and `y` are the rotation and the outcome of the
newly measured qubit and `amp(·)` are the amplitudes for the first `n`.  It holds for every
matrix `U`, unitary or not. -/
theorem amp_succ_true (n : ℕ) (U : Fin (n + 1) → Bool → Bool → ℂ) (y : Fin (n + 1) → Bool) :
    amp (n + 1) U y true
      = U (Fin.last n) (y (Fin.last n)) true
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true
        + U (Fin.last n) (y (Fin.last n)) false
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) false := by
  rw [amp_succ]; simp

/-- **The recursion of the amplitudes** at the bit `−1` of the last qubit (Sec. IV.A, the same
sentence as `amp_succ_true`).  The amplitude at the bit `−1` of the last qubit is
`U y 1 · amp(1) − U y (−1) · amp(−1)`: the factor `Z_{N−1}` changes the sign of the amplitude
where the newly measured qubit read `−1`.  It holds for every matrix `U`, unitary or not. -/
theorem amp_succ_false (n : ℕ) (U : Fin (n + 1) → Bool → Bool → ℂ) (y : Fin (n + 1) → Bool) :
    amp (n + 1) U y false
      = U (Fin.last n) (y (Fin.last n)) true
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true
        - U (Fin.last n) (y (Fin.last n)) false
          * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) false := by
  rw [amp_succ]; simp; ring

/-- the ratio of the last qubit's two amplitudes given the outcomes `y` of the measured qubits:
the amplitude at the bit `−1` over the amplitude at the bit `1` (`0` where the latter vanishes) -/
noncomputable def ratio (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (y : Fin n → Bool) : ℂ :=
  amp n U y false / amp n U y true

/-- **The first ratio** (Sec. IV.A: "From `r₁ = 1`, each joint outcome gives its own chain of
these maps").  With one qubit and no measured qubit the ratio of the two amplitudes is `1`. -/
theorem ratio_zero (U : Fin 0 → Bool → Bool → ℂ) (y : Fin 0 → Bool) : ratio 0 U y = 1 := by
  simp [ratio, amp_zero]

/-- the number `t` of a rotation `V` and an outcome `y` of its qubit: `V y (−1) / V y 1` -/
noncomputable def tOf (V : Bool → Bool → ℂ) (y : Bool) : ℂ := V y false / V y true

/-- **The recursion of the ratio** (Sec. IV.A: "so the ratio of the last qubit's two amplitudes
given the outcomes of the others is `r_N = (1 − t r_{N−1})/(1 + t r_{N−1})`: `r_{N−1}` is the
same ratio for qubit `N − 1` given the outcomes before it").  Where the newly measured qubit's
rotation has a nonzero entry `U y 1` at its outcome `y`, and the earlier amplitude at the bit `1`
does not vanish, the new ratio is `moebius t r` with `t = U y (−1) / U y 1` (`tOf`) and `r` the
earlier ratio.  The statement does not ask that the denominator `1 + t r` be nonzero: where it
vanishes both sides are `0` in Lean's division.  It does not say which two values `t` takes; that
is `tOf_false`. -/
theorem ratio_succ (n : ℕ) (U : Fin (n + 1) → Bool → Bool → ℂ) (y : Fin (n + 1) → Bool)
    (hu : U (Fin.last n) (y (Fin.last n)) true ≠ 0)
    (hA : amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true ≠ 0) :
    ratio (n + 1) U y
      = moebius (tOf (U (Fin.last n)) (y (Fin.last n)))
          (ratio n (fun i => U i.castSucc) (fun i => y i.castSucc)) := by
  unfold ratio moebius tOf
  rw [amp_succ_false, amp_succ_true]
  rw [← mul_div_mul_left _ (1 + _) (mul_ne_zero hu hA)]
  congr 1 <;> field_simp

/-- **The two numbers of a rotation** (Sec. IV.A: "and `t` is one of two numbers, `t₀` or
`−1/conj t₀`, fixed by the rotation of qubit `N − 1` and its outcome").  For a matrix `V` whose two
rows are orthogonal, as the rows of a unitary are, with the entries `V 1 (−1)` and `V (−1) 1`
nonzero, the number for the outcome `−1` is `tOne` of the number `t₀` for the outcome `1`.  The
outcome `1` gives `t₀`.  The statement does not ask that the rows be normalized. -/
theorem tOf_false (V : Bool → Bool → ℂ)
    (horth : V true true * conj (V false true) + V true false * conj (V false false) = 0)
    (hb : V true false ≠ 0) (hc : V false true ≠ 0) :
    tOf V false = tOne (tOf V true) := by
  unfold tOf tOne
  have hb' : conj (V true false) ≠ 0 := by simpa using hb
  have h := congrArg conj horth
  simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h
  rw [map_div₀, div_div_eq_mul_div, div_eq_div_iff hc hb']
  linear_combination h

/-- the numbers `t₀` of the rotations of the measured qubits, the last measured qubit first: the
order in which `chain` takes them -/
noncomputable def tList : (n : ℕ) → (Fin n → Bool → Bool → ℂ) → List ℂ
  | 0, _ => []
  | n + 1, U => tOf (U (Fin.last n)) true :: tList n (fun i => U i.castSucc)

/-- there is one number `t₀` for each measured qubit -/
lemma tList_length : ∀ (n : ℕ) (U : Fin n → Bool → Bool → ℂ), (tList n U).length = n
  | 0, _ => rfl
  | n + 1, U => by simp [tList, tList_length n]

/-- **Generic rotations keep the ratios in the chain** (Sec. IV.A: "From `r₁ = 1`, each joint
outcome gives its own chain of these maps").  Let the two rows of each rotation `U i` be
orthogonal (`horth`), with the entry `U i (−1) 1` nonzero (`hc`), and let the numbers `t₀` of the
rotations be generic in the tree's sense, `GenericChain (tList n U)`, the last measured qubit
first.  Then at every joint outcome `y` the amplitude of the last qubit at the bit `1` is nonzero
and the ratio of its two amplitudes is a value of `chain (tList n U)`.  `Generic` gives
`t₀ ≠ 0`, hence the entries `U i 1 1` and `U i 1 (−1)` nonzero.  Besides the orthogonality of
the rows, which stands for unitarity, the statement adds to `Generic` only the condition
`U i (−1) 1 ≠ 0`, which a unitary meets where `U i 1 (−1) ≠ 0` (`unitary_conditions`). -/
theorem amp_true_ne_zero_ratio_mem : ∀ (n : ℕ) (U : Fin n → Bool → Bool → ℂ),
    (∀ i, U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0) →
    (∀ i, U i false true ≠ 0) → GenericChain (tList n U) →
    ∀ y, amp n U y true ≠ 0 ∧ ratio n U y ∈ chain (tList n U)
  | 0, U, _, _, _, y => ⟨by simp [amp_zero], by simp [ratio_zero, tList, chain]⟩
  | n + 1, U, horth, hc, hgen, y => by
    simp only [tList, GenericChain] at hgen
    simp only [tList, chain]
    obtain ⟨hg, hrest⟩ := hgen
    obtain ⟨hA, hmem⟩ := amp_true_ne_zero_ratio_mem n (fun i => U i.castSucc)
      (fun i => horth _) (fun i => hc _) hrest (fun i => y i.castSucc)
    set V := U (Fin.last n) with hV
    set r := ratio n (fun i => U i.castSucc) (fun i => y i.castSucc) with hr
    have hne : V true false ≠ 0 ∧ V true true ≠ 0 := by
      have := hg.ne; unfold tOf at this; exact div_ne_zero_iff.mp this
    have key : ∀ b : Bool, V b true ≠ 0 ∧ 1 + tOf V b * r ≠ 0 ∧
        moebius (tOf V b) r ∈ step (tOf V true) (chain (tList n fun i => U i.castSucc)) := by
      intro b
      cases b
      · rw [tOf_false V (horth _) hne.1 (hc _)]
        exact ⟨hc _, hg.den₁ r hmem, mem_union_right _ (mem_image_of_mem _ hmem)⟩
      · exact ⟨hne.2, hg.den₀ r hmem, mem_union_left _ (mem_image_of_mem _ hmem)⟩
    obtain ⟨hu, hden, hstep⟩ := key (y (Fin.last n))
    refine ⟨?_, ?_⟩
    · rw [amp_succ_true]
      have : V (y (Fin.last n)) true * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true
          + V (y (Fin.last n)) false * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) false
          = V (y (Fin.last n)) true * amp n (fun i => U i.castSucc) (fun i => y i.castSucc) true
            * (1 + tOf V (y (Fin.last n)) * r) := by
        rw [hr]; unfold tOf ratio; field_simp
      rw [this]
      exact mul_ne_zero (mul_ne_zero hu hA) hden
    · rw [ratio_succ n U y hu hA]
      exact hstep

/-- **Every amplitude of the state is nonzero** (Sec. IV.A: "which generic rotations avoid, as
they keep every ratio away from `0` and `∞`").  Under the hypotheses of
`amp_true_ne_zero_ratio_mem`, the amplitude `amp n U k v` is nonzero at every joint outcome `k`
of the measured qubits and both bits `v` of the last qubit.  So with `pr k v := ‖amp n U k v‖ ^ 2`
the content of `Condition.random_state pr` holds: every joint outcome occurs with either bit of
the last qubit.  The statement does not form the conditional probabilities; that each lies
strictly between `0` and `1` follows from it but is not stated here (`state_cond_lt` states the
upper half for the state).  It is about the amplitudes without the factor `2^{−(n+1)/2}` and
before the last qubit's own rotation (`state_pos`). -/
theorem amp_pos (n : ℕ) (U : Fin n → Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U)) :
    ∀ k v, 0 < ‖amp n U k v‖ ^ 2 := by
  intro k v
  obtain ⟨hA, hmem⟩ := amp_true_ne_zero_ratio_mem n U horth hc hgen k
  have hne : amp n U k v ≠ 0 := by
    cases v
    · have hr : ratio n U k ≠ 0 := (chain_card _ hgen).2 _ hmem
      have : amp n U k false = ratio n U k * amp n U k true := by
        unfold ratio; rw [div_mul_cancel₀ _ hA]
      rw [this]; exact mul_ne_zero hr hA
    · exact hA
  positivity

/-- **Each joint outcome gives its own ratio** (Sec. IV.A: "Each map is one to one, and the two
maps give one value only from two earlier values in the ratio `−|t₀|²`, which generic rotations
avoid").  Under the hypotheses of `amp_true_ne_zero_ratio_mem`, the map from the joint outcomes
of the `n` measured qubits to the ratio of the last qubit's two amplitudes is one to one. -/
theorem ratio_injective : ∀ (n : ℕ) (U : Fin n → Bool → Bool → ℂ),
    (∀ i, U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0) →
    (∀ i, U i false true ≠ 0) → GenericChain (tList n U) → Function.Injective (ratio n U)
  | 0, _, _, _, _ => fun a b _ => Subsingleton.elim a b
  | n + 1, U, horth, hc, hgen => by
    intro y y' h
    have hgen' := hgen
    simp only [tList, GenericChain] at hgen'
    obtain ⟨hg, hrest⟩ := hgen'
    have ih := ratio_injective n (fun i => U i.castSucc) (fun i => horth _) (fun i => hc _) hrest
    set V := U (Fin.last n) with hV
    have hne : V true false ≠ 0 ∧ V true true ≠ 0 := by
      have := hg.ne; unfold tOf at this; exact div_ne_zero_iff.mp this
    have hf : tOf V false = tOne (tOf V true) := tOf_false V (horth _) hne.1 (hc _)
    have hu : ∀ b : Bool, V b true ≠ 0 := fun b => by cases b; exacts [hc _, hne.2]
    have hden : ∀ b : Bool, ∀ z ∈ chain (tList n fun i => U i.castSucc),
        1 + tOf V b * z ≠ 0 := by
      intro b z hz; cases b
      · rw [hf]; exact hg.den₁ z hz
      · exact hg.den₀ z hz
    have htne : ∀ b : Bool, tOf V b ≠ 0 := by
      intro b; cases b
      · rw [hf]; exact tOne_ne_zero hg.ne
      · exact hg.ne
    obtain ⟨hA, hm⟩ := amp_true_ne_zero_ratio_mem n _ (fun i => horth _) (fun i => hc _) hrest
      (fun i => y i.castSucc)
    obtain ⟨hA', hm'⟩ := amp_true_ne_zero_ratio_mem n _ (fun i => horth _) (fun i => hc _) hrest
      (fun i => y' i.castSucc)
    rw [ratio_succ n U y (hu _) hA, ratio_succ n U y' (hu _) hA'] at h
    have hlast : y (Fin.last n) = y' (Fin.last n) := by
      by_contra hb
      have hcol : ∀ z ∈ chain (tList n fun i => U i.castSucc),
          ∀ z' ∈ chain (tList n fun i => U i.castSucc),
          moebius (tOf V true) z = moebius (tOf V false) z' → False := by
        intro z hz z' hz' he
        rw [hf] at he
        exact hg.noCollision z hz z' hz' (moebius_collision _ _ z z' (hg.den₀ z hz)
          (by rw [← hf]; exact hden false z' hz') (tOne_ne_zero hg.ne) he)
      cases hy : y (Fin.last n) <;> cases hy' : y' (Fin.last n) <;> rw [hy, hy'] at h hb
      · exact hb rfl
      · exact hcol _ hm' _ hm h.symm
      · exact hcol _ hm _ hm' h
      · exact hb rfl
    rw [hlast] at h
    have hinit := ih (moebius_injOn _ (htne _) (hden _ _ hm) (hden _ _ hm') h)
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hinit j

/-- **The ratios of the state are the values of the chain** (Sec. IV.A: "From `r₁ = 1`, each
joint outcome gives its own chain of these maps").  Under the hypotheses of
`amp_true_ne_zero_ratio_mem`, the set of the ratios of the last qubit's two amplitudes over the
`2^n` joint outcomes is `chain (tList n U)`, whose `2^n` values `chain_card` counts.  This joins
the state with `chain_card`, which speaks of the values of the maps alone. -/
theorem image_ratio (n : ℕ) (U : Fin n → Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U)) :
    univ.image (ratio n U) = chain (tList n U) := by
  have hsub : univ.image (ratio n U) ⊆ chain (tList n U) := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := mem_image.mp hz
    exact (amp_true_ne_zero_ratio_mem n U horth hc hgen y).2
  refine eq_of_subset_of_card_le hsub ?_
  rw [(chain_card _ hgen).1, tList_length,
    card_image_of_injective _ (ratio_injective n U horth hc hgen)]
  simp

/-- **The conditional states of the last qubit all differ** (Sec. IV.A: "So the last qubit has a
different conditional state, with a probability strictly between `0` and `1`, for each of the
`2^{N−1}` joint outcomes").  Under the hypotheses of `amp_true_ne_zero_ratio_mem`, no two joint
outcomes `j` and `k` of the measured qubits give the last qubit one conditional state: the
amplitudes given `j` are those given `k` times a nonzero factor only where `j = k`.  This is the
content of `Condition.all_differ` for `ψ (k, w) := amp n U k w`, unfolded as `Sources.lean` writes
it.  `Main.overlap_bound`, `Main.outcomes_missing` and `Main.overlap_lightest` take
`Condition.all_differ` by their binders, and `Main.random_state_not_held` takes it with
`Condition.random_state`, the joint outcomes being `Fin n → Bool`.  `Main.ceiling_in_step` takes
`state_pos` directly (and `amp_pos` before the last rotation), its joint outcomes being `Fin (N − 1)
→ Bool`; `Main.ceiling`, whose joint outcomes are `Fin (2 ^ (N − 1))`, takes it only through a
numbering of the joint outcomes.  The statement is about the amplitudes without the factor
`2^{−(n+1)/2}` and before the last qubit's own rotation; `state_all_differ` is the statement for the
state. -/
theorem amp_all_differ (n : ℕ) (U : Fin n → Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U)) :
    ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, amp n U j w = c * amp n U k w) → j = k := by
  rintro j k ⟨c, hc0, h⟩
  apply ratio_injective n U horth hc hgen
  unfold ratio
  rw [h false, h true, mul_div_mul_left _ _ hc0]

/-- **A rotation of the last qubit** (Sec. IV.A: "Rotate each qubit of a linear cluster state of
`N` qubits by a generic single-qubit unitary").  `rotAmp V n U k v` is the amplitude that the
last qubit, rotated by `V`, shows the outcome `v` at the joint outcome `k` of the measured
qubits: `V v 1 · amp(1) + V v (−1) · amp(−1)`, without the factor `2^{−(n+1)/2}`. -/
noncomputable def rotAmp (V : Bool → Bool → ℂ) (n : ℕ) (U : Fin n → Bool → Bool → ℂ)
    (k : Fin n → Bool) (v : Bool) : ℂ :=
  V v true * amp n U k true + V v false * amp n U k false

/-- **An invertible map keeps conditional states apart** (Sec. IV.A).  For amplitudes `ψ k w` of
any family of joint outcomes `k` whose conditional states all differ, and a 2×2 matrix `V` with
nonzero determinant, the amplitudes `V v 1 · ψ k 1 + V v (−1) · ψ k (−1)` again give no two joint
outcomes one conditional state.  The statement does not ask that `V` be unitary. -/
theorem all_differ_rotate {K : Type*} (ψ : K → Bool → ℂ) (V : Bool → Bool → ℂ)
    (hψ : ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, ψ j w = c * ψ k w) → j = k)
    (hdet : V true true * V false false - V true false * V false true ≠ 0) :
    ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ v,
      V v true * ψ j true + V v false * ψ j false
        = c * (V v true * ψ k true + V v false * ψ k false)) → j = k := by
  rintro j k ⟨c, hc0, h⟩
  refine hψ j k ⟨c, hc0, fun w => ?_⟩
  have h1 := h true
  have h2 := h false
  have hp : (V true true * V false false - V true false * V false true)
      * (ψ j true - c * ψ k true) = 0 := by
    linear_combination V false false * h1 - V true false * h2
  have hq : (V true true * V false false - V true false * V false true)
      * (ψ j false - c * ψ k false) = 0 := by
    linear_combination V true true * h2 - V false true * h1
  cases w
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hdet)

/-- **The rotated last qubit's conditional states all differ** (Sec. IV.A: "So the last qubit has
a different conditional state, with a probability strictly between `0` and `1`, for each of the
`2^{N−1}` joint outcomes").  Under the hypotheses of `amp_true_ne_zero_ratio_mem`, and a rotation
`V` of the last qubit with nonzero determinant, the content of `Condition.all_differ` holds for
`ψ (k, v) := rotAmp V n U k v`, unfolded as `Sources.lean` writes it.  The statement does not ask
that `V` be unitary, and it does not say that the rotated amplitudes are nonzero
(`rotated_amp_pos`). -/
theorem rotated_all_differ (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U))
    (hdet : V true true * V false false - V true false * V false true ≠ 0) :
    ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ v, rotAmp V n U j v = c * rotAmp V n U k v) → j = k :=
  all_differ_rotate (amp n U) V (amp_all_differ n U horth hc hgen) hdet

/-- **The rotated amplitudes are nonzero** (Sec. IV.A: "which generic rotations avoid, as they
keep every ratio away from `0` and `∞`").  Under the hypotheses of
`amp_true_ne_zero_ratio_mem`, and a rotation `V` of the last qubit with
`V v 1 + V v (−1) · z ≠ 0` for both outcomes `v` and every value `z` of `chain (tList n U)`
(`hV`, two conditions of the kind of `den₀` and `den₁` of `Generic`), every rotated amplitude is
nonzero: with `pr k v := ‖rotAmp V n U k v‖ ^ 2` the content of `Condition.random_state pr`
holds.  The statement does not ask that `V` be unitary or invertible. -/
theorem rotated_amp_pos (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U))
    (hV : ∀ v, ∀ z ∈ chain (tList n U), V v true + V v false * z ≠ 0) :
    ∀ k v, 0 < ‖rotAmp V n U k v‖ ^ 2 := by
  intro k v
  obtain ⟨hA, hmem⟩ := amp_true_ne_zero_ratio_mem n U horth hc hgen k
  have : rotAmp V n U k v = amp n U k true * (V v true + V v false * ratio n U k) := by
    unfold rotAmp ratio; field_simp
  have hne : rotAmp V n U k v ≠ 0 := by
    rw [this]; exact mul_ne_zero hA (hV v _ hmem)
  positivity

/-- a nonzero common factor `a` keeps the conditional states of `ψ` apart -/
lemma all_differ_smul {K : Type*} (ψ : K → Bool → ℂ) (a : ℂ) (ha : a ≠ 0)
    (h : ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, ψ j w = c * ψ k w) → j = k) :
    ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, a * ψ j w = c * (a * ψ k w)) → j = k := by
  rintro j k ⟨c, hc, hw⟩
  refine h j k ⟨c, hc, fun w => ?_⟩
  have := hw w
  rw [mul_left_comm] at this
  exact mul_left_cancel₀ ha this

/-- a nonzero common factor `a` keeps every amplitude of `ψ` nonzero -/
lemma pos_smul {K : Type*} (ψ : K → Bool → ℂ) (a : ℂ) (ha : a ≠ 0)
    (h : ∀ k v, 0 < ‖ψ k v‖ ^ 2) : ∀ k v, 0 < ‖a * ψ k v‖ ^ 2 := by
  intro k v
  rw [norm_mul, mul_pow]
  exact mul_pos (pow_pos (norm_pos_iff.mpr ha) 2) (h k v)

/-- the common factor `2^{−(n+1)/2}` of the cluster state of `n + 1` qubits -/
noncomputable def normFactor (n : ℕ) : ℂ := ((Real.sqrt (2 ^ (n + 1)) : ℝ) : ℂ)⁻¹

/-- the factor `2^{−(n+1)/2}` is not zero -/
lemma normFactor_ne_zero (n : ℕ) : normFactor n ≠ 0 := by
  unfold normFactor
  have : Real.sqrt (2 ^ (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr this)

/-- the factor squared is `2^{−(n+1)}` -/
lemma norm_normFactor_sq (n : ℕ) : ‖normFactor n‖ ^ 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
  unfold normFactor
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity)]

/-- **The rotated cluster state** (Sec. IV.A: "Rotate each qubit of a linear cluster state of
`N` qubits by a generic single-qubit unitary, and measure the first `N − 1` in the computational
basis").  The state of `n + 1` qubits, every qubit rotated, the first `n` by `U` and the last by
`V`, as a function of the joint outcome `p.1` of the first `n` qubits and the outcome `p.2` of the
last: `2^{−(n+1)/2}` (`normFactor`) times `rotAmp V n U p.1 p.2`.  This is the form
`K × Bool → ℂ` in which the conditions of `Sources.lean` take a state.  The definition does not
ask that the rotations be unitary. -/
noncomputable def state (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (p : (Fin n → Bool) × Bool) : ℂ :=
  normFactor n * rotAmp V n U p.1 p.2

/-- **The state's conditional states all differ** (Sec. IV.A: "So the last qubit has a different
conditional state, with a probability strictly between `0` and `1`, for each of the `2^{N−1}`
joint outcomes").  Under the hypotheses of `rotated_all_differ`, the content of
`Condition.all_differ (state n U V)`, unfolded as `Sources.lean` writes it.  The statement does
not ask that the rotations be unitary. -/
theorem state_all_differ (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U))
    (hdet : V true true * V false false - V true false * V false true ≠ 0) :
    ∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, state n U V (j, w) = c * state n U V (k, w)) → j = k :=
  all_differ_smul (rotAmp V n U) _ (normFactor_ne_zero n)
    (rotated_all_differ n U V horth hc hgen hdet)

/-- **Every joint outcome occurs with either bit in the state** (Sec. IV.A: "which generic
rotations avoid, as they keep every ratio away from `0` and `∞`").  Under the hypotheses of
`rotated_amp_pos`, every amplitude of the state is nonzero: the content of
`Condition.random_state (fun k v => ‖state n U V (k, v)‖ ^ 2)`.  At the ratio of the joint
outcome `k`, `hV` says that the amplitude of `k` and `v` after the last rotation is nonzero, so
the statement takes this of `V`; the paper does not state the condition, and for a unitary `V`
it follows from the tree's `Generic` of `tOf V true` (`generic_last`). -/
theorem state_pos (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U))
    (hV : ∀ v, ∀ z ∈ chain (tList n U), V v true + V v false * z ≠ 0) :
    ∀ k v, 0 < ‖state n U V (k, v)‖ ^ 2 :=
  pos_smul (rotAmp V n U) _ (normFactor_ne_zero n) (rotated_amp_pos n U V horth hc hgen hV)

/-- **The state's conditional probabilities lie below one** (Sec. IV.A: "with a probability
strictly between `0` and `1`").  Under the hypotheses of `rotated_amp_pos`, at every joint
outcome `k` the weight `‖state n U V (k, v)‖ ^ 2` of either bit, a probability where the
rotations are unitary (`state_normalized`), is strictly below the weight of `k`, the sum over the
two bits.  With `state_pos` the conditional probability of each bit given `k` lies strictly
between `0` and `1`.  It follows from `state_pos` alone. -/
theorem state_cond_lt (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (horth : ∀ i,
      U i true true * conj (U i false true) + U i true false * conj (U i false false) = 0)
    (hc : ∀ i, U i false true ≠ 0) (hgen : GenericChain (tList n U))
    (hV : ∀ v, ∀ z ∈ chain (tList n U), V v true + V v false * z ≠ 0) :
    ∀ k v, ‖state n U V (k, v)‖ ^ 2
      < ‖state n U V (k, true)‖ ^ 2 + ‖state n U V (k, false)‖ ^ 2 := by
  intro k v
  have h1 := state_pos n U V horth hc hgen hV k true
  have h2 := state_pos n U V horth hc hgen hV k false
  cases v <;> linarith

/-- the parallelogram law, `|a + b|² + |a − b|² = 2|a|² + 2|b|²` -/
lemma norm_add_sq_add_norm_sub_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]; ring

/-- **The weights of the amplitudes double with each measured qubit** (Sec. IV.A).  Where each
rotation `U i` has columns of norm one, `‖U i 1 x‖ ^ 2 + ‖U i (−1) x‖ ^ 2 = 1` for both `x`, as a
unitary has, the sum over all joint outcomes and both bits of the last qubit of
`‖amp n U y w‖ ^ 2` is `2^(n+1)`.  The step: `|a + b|² + |a − b|² = 2|a|² + 2|b|²` on
`amp_succ_true` and `amp_succ_false`.  The statement does not ask that the columns be orthogonal. -/
theorem amp_sum : ∀ (n : ℕ) (U : Fin n → Bool → Bool → ℂ),
    (∀ i x, ‖U i true x‖ ^ 2 + ‖U i false x‖ ^ 2 = 1) →
    ∑ y, (‖amp n U y true‖ ^ 2 + ‖amp n U y false‖ ^ 2) = 2 ^ (n + 1)
  | 0, U, _ => by simp [amp_zero]; norm_num
  | n + 1, U, hcol => by
    have ih := amp_sum n (fun i => U i.castSucc) (fun i x => hcol _ x)
    have hx : ∀ (a : Bool) (y : Fin n → Bool),
        (Fin.snocEquiv (fun _ => Bool)) (a, y) = Fin.snoc (α := fun _ => Bool) y a :=
      fun _ _ => rfl
    have hi : ∀ (a : Bool) (y : Fin n → Bool),
        (fun i : Fin n => Fin.snoc (α := fun _ => Bool) y a i.castSucc) = y :=
      fun a y => funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) _ _ _
    rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hx, amp_succ_true, amp_succ_false, Fin.snoc_last, hi]
    rw [← sum_add_distrib, show (2 : ℝ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) by ring, ← ih, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [norm_add_sq_add_norm_sub_sq, norm_add_sq_add_norm_sub_sq]
    simp only [norm_mul, mul_pow]
    linear_combination (2 * ‖amp n (fun i => U i.castSucc) y true‖ ^ 2) * hcol (Fin.last n) true
      + (2 * ‖amp n (fun i => U i.castSucc) y false‖ ^ 2) * hcol (Fin.last n) false

/-- **A rotation with orthonormal columns keeps the weights** (Sec. IV.A).  For a matrix `V`
whose columns have norm one (`hVn`) and are orthogonal (`hVo`), as a unitary's are,
`‖V 1 1 a + V 1 (−1) b‖ ^ 2 + ‖V (−1) 1 a + V (−1) (−1) b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2`. -/
theorem norm_rotate (V : Bool → Bool → ℂ)
    (hVn : ∀ x, ‖V true x‖ ^ 2 + ‖V false x‖ ^ 2 = 1)
    (hVo : V true true * conj (V true false) + V false true * conj (V false false) = 0)
    (a b : ℂ) :
    ‖V true true * a + V true false * b‖ ^ 2 + ‖V false true * a + V false false * b‖ ^ 2
      = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 := hVn true
  have h2 := hVn false
  simp only [Complex.sq_norm] at h1 h2 ⊢
  rw [Complex.normSq_add, Complex.normSq_add]
  simp only [Complex.normSq_mul]
  have hre : (V true true * a * conj (V true false * b)).re
      + (V false true * a * conj (V false false * b)).re
      = ((V true true * conj (V true false) + V false true * conj (V false false))
          * (a * conj b)).re := by
    rw [← Complex.add_re]; congr 1; simp only [map_mul]; ring
  rw [hVo, zero_mul, Complex.zero_re] at hre
  linear_combination (Complex.normSq a) * h1 + (Complex.normSq b) * h2 + 2 * hre

/-- **The state is a state** (Sec. IV.A: "Rotate each qubit of a linear cluster state of `N`
qubits by a generic single-qubit unitary").  Where the rotations `U i` have columns of norm one
(`hcol`) and the last rotation `V` has orthonormal columns (`hVn`, `hVo`), as unitaries have,
the probabilities of the state sum to one: the content of `Condition.normalized (state n U V)`.
The statement asks no genericity. -/
theorem state_normalized (n : ℕ) (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ)
    (hcol : ∀ i x, ‖U i true x‖ ^ 2 + ‖U i false x‖ ^ 2 = 1)
    (hVn : ∀ x, ‖V true x‖ ^ 2 + ‖V false x‖ ^ 2 = 1)
    (hVo : V true true * conj (V true false) + V false true * conj (V false false) = 0) :
    ∑ p, ‖state n U V p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, state, rotAmp, norm_mul, mul_pow, norm_normFactor_sq]
  have : ∀ k : Fin n → Bool,
      ((2 : ℝ) ^ (n + 1))⁻¹ * ‖V true true * amp n U k true + V true false * amp n U k false‖ ^ 2
        + ((2 : ℝ) ^ (n + 1))⁻¹
          * ‖V false true * amp n U k true + V false false * amp n U k false‖ ^ 2
      = ((2 : ℝ) ^ (n + 1))⁻¹ * (‖amp n U k true‖ ^ 2 + ‖amp n U k false‖ ^ 2) := by
    intro k; rw [← mul_add, norm_rotate V hVn hVo]
  rw [sum_congr rfl fun k _ => this k, ← mul_sum, amp_sum n U hcol]
  exact inv_mul_cancel₀ (by positivity)

/-- **What a unitary meets** (Sec. IV.A: "a generic single-qubit unitary").  A unitary 2×2
matrix `Matrix.of V` has orthogonal rows (`horth`), columns of
norm one (`hcol`, `hVn`), orthogonal columns (`hVo`), a nonzero determinant (`hdet`, here
written out), and `V (−1) 1 ≠ 0` wherever `V 1 (−1) ≠ 0`, which with `Generic.ne` gives `hc`. -/
theorem unitary_conditions (V : Bool → Bool → ℂ)
    (hV : Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ) :
    V true true * conj (V false true) + V true false * conj (V false false) = 0 ∧
    (∀ x, ‖V true x‖ ^ 2 + ‖V false x‖ ^ 2 = 1) ∧
    V true true * conj (V true false) + V false true * conj (V false false) = 0 ∧
    V true true * V false false - V true false * V false true ≠ 0 ∧
    (V true false ≠ 0 → V false true ≠ 0) := by
  have h1 : Matrix.of V * star (Matrix.of V) = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have h2 : star (Matrix.of V) * Matrix.of V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have r : ∀ i j, V i true * conj (V j true) + V i false * conj (V j false)
      = if i = j then 1 else 0 := by
    intro i j
    have := congrArg (fun M : Matrix Bool Bool ℂ => M i j) h1
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Matrix.star_apply,
      Matrix.of_apply, Complex.star_def] using this
  have c : ∀ i j, conj (V true i) * V true j + conj (V false i) * V false j
      = if i = j then 1 else 0 := by
    intro i j
    have := congrArg (fun M : Matrix Bool Bool ℂ => M i j) h2
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Matrix.star_apply,
      Matrix.of_apply, Complex.star_def] using this
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  refine ⟨by simpa using r true false, fun x => ?_, ?_, ?_, ?_⟩
  · have := c x x
    simp only [↓reduceIte] at this
    exact_mod_cast (by push_cast [nsq]; exact this :
      ((‖V true x‖ ^ 2 + ‖V false x‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))
  · have := c false true
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    linear_combination this
  · intro hD
    have htt := r true true
    have hff := r false false
    have htf := r true false
    simp only [↓reduceIte, Bool.true_eq_false] at htt hff htf
    have hL : (V true true * V false false - V true false * V false true)
        * conj (V true true * V false false - V true false * V false true)
        + (V true true * conj (V false true) + V true false * conj (V false false))
          * conj (V true true * conj (V false true) + V true false * conj (V false false))
        = (V true true * conj (V true true) + V true false * conj (V true false))
          * (V false true * conj (V false true) + V false false * conj (V false false)) := by
      simp only [map_sub, map_mul, map_add, Complex.conj_conj]; ring
    rw [hD, htf, htt, hff] at hL
    simp at hL
  · intro hb hc0
    have htt := r true true
    have ctt := c true true
    simp only [↓reduceIte] at htt ctt
    rw [hc0] at ctt
    have : V true false * conj (V true false) = 0 := by
      linear_combination htt - ctt
    rw [Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at this
    exact hb this

/-- `GenericChain (tList n U)` gives `U i 1 (−1) ≠ 0` for every measured qubit (`Generic.ne`) -/
lemma tList_entries : ∀ (n : ℕ) (U : Fin n → Bool → Bool → ℂ), GenericChain (tList n U) →
    ∀ i, U i true false ≠ 0
  | 0, _, _, i => i.elim0
  | n + 1, U, h, i => by
    simp only [tList, GenericChain] at h
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have := h.1.ne; unfold tOf at this; exact (div_ne_zero_iff.mp this).1
    · exact tList_entries n (fun i => U i.castSucc) h.2 j

/-- **A generic last rotation keeps every amplitude nonzero** (Sec. IV.A: "Rotate each qubit
of a linear cluster state of `N` qubits by a generic single-qubit unitary").  For a unitary `V`,
the tree's `Generic (tOf V true) S` gives `V v 1 + V v (−1) · z ≠ 0` for both outcomes `v` and
every `z ∈ S`, the condition `hV` of `rotated_amp_pos` and `state_pos`.  Of `Generic` it uses
`ne`, `den₀` and `den₁`, with `tOf_false` for the outcome `−1`. -/
theorem generic_last (V : Bool → Bool → ℂ) (hVu : Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ)
    (S : Finset ℂ) (hg : Generic (tOf V true) S) :
    ∀ v, ∀ z ∈ S, V v true + V v false * z ≠ 0 := by
  obtain ⟨horth, -, -, -, hrow⟩ := unitary_conditions V hVu
  have hne : V true false ≠ 0 ∧ V true true ≠ 0 := by
    have := hg.ne; unfold tOf at this; exact div_ne_zero_iff.mp this
  have hc : V false true ≠ 0 := hrow hne.1
  have hf := tOf_false V horth hne.1 hc
  have key : ∀ v, V v true ≠ 0 → ∀ z, V v true + V v false * z
      = V v true * (1 + tOf V v * z) := by
    intro v hv z; unfold tOf; field_simp
  intro v z hz
  cases v
  · rw [key false hc z, hf]; exact mul_ne_zero hc (hg.den₁ z hz)
  · rw [key true hne.2 z]; exact mul_ne_zero hne.2 (hg.den₀ z hz)

/-- **The paper's case: generic unitary rotations** (Sec. IV.A: "A linear cluster state with one
layer of generic rotations reaches the same limit", and "So the last qubit has a different
conditional state, with a probability strictly between `0` and `1`, for each of the `2^{N−1}` joint
outcomes").  Let every rotation be unitary (`hU`, `hVu`) and generic: "generic" is the tree's
`Generic` for each of the `n + 1` rotations, one step of the chain each, the last qubit's rotation
at the head of the list (`hgen`).  Of the last rotation only `ne`, `den₀` and `den₁` are used; they
say that the amplitude of each joint outcome and each outcome of the last qubit after its rotation
is nonzero, so that a generic rotation of the last qubit turns none of its conditional states into a
basis state.  Then the state meets, unfolded, the two conditions that `Main.random_state_not_held`
takes of `ψ`, `Condition.all_differ` and `Condition.random_state`, and it is normalized
(`Condition.normalized`), which `Main.overlap_lightest` takes of `ψ` (`hψ`) and which makes the sum
on the right of `Main.overlap_bound` a probability.  The limit itself is
`Main.random_state_not_held` and `Main.ceiling_in_step` applied to these conditions.  The statement
does not say that unitaries meet `hgen` off a set of measure zero; for the rotations of unit
quaternions that is `nongeneric_layer_null` at `n + 1`, and `cluster_state_ae` gives the conclusion
for almost every such layer. -/
theorem cluster_state_conditions (n : ℕ) (U : Fin n → Bool → Bool → ℂ)
    (V : Bool → Bool → ℂ)
    (hU : ∀ i, Matrix.of (U i) ∈ Matrix.unitaryGroup Bool ℂ)
    (hVu : Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ)
    (hgen : GenericChain (tOf V true :: tList n U)) :
    (∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, state n U V (j, w) = c * state n U V (k, w)) → j = k) ∧
    (∀ k v, 0 < ‖state n U V (k, v)‖ ^ 2) ∧ ∑ p, ‖state n U V p‖ ^ 2 = 1 := by
  obtain ⟨hgV, hgU⟩ := hgen
  have horth := fun i => (unitary_conditions _ (hU i)).1
  have hcol := fun i => (unitary_conditions _ (hU i)).2.1
  have hc := fun i => (unitary_conditions _ (hU i)).2.2.2.2 (tList_entries n U hgU i)
  obtain ⟨-, hVn, hVo, hdet, -⟩ := unitary_conditions V hVu
  exact ⟨state_all_differ n U V horth hc hgU hdet,
    state_pos n U V horth hc hgU (generic_last V hVu _ hgV),
    state_normalized n U V hcol hVn hVo⟩

/-- **A generic step exists on every set without `0`** (Sec. IV.A: "which generic rotations
avoid, as they keep every ratio away from `0` and `∞`").  For every finite set `S` of
nonzero values there is a `t₀`, here a positive real number, with `Generic t₀ S`: each condition
of `Generic` excludes finitely many positive reals (`t₀ = −1/z`, `1/z`, `z`, `−z`, and
`t₀² = −z'/z`), and a real above all of them is left.  The condition `0 ∉ S` is needed: on
a set that holds `0` no `t₀` is generic, since `noCollision` fails at `z = z′ = 0`.  The statement
does not say that the excluded values form a set of measure zero; that is `nongeneric_null`. -/
theorem generic_exists (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) : ∃ t₀ : ℂ, Generic t₀ S := by
  classical
  set B : Finset ℝ := S.image (fun z => (-1 / z).re) ∪ S.image (fun z => (1 / z).re)
    ∪ S.image (fun z => z.re) ∪ S.image (fun z => -z.re)
    ∪ (S ×ˢ S).image (fun p => Real.sqrt (-(p.2 / p.1)).re) with hB
  set r : ℝ := 1 + ∑ b ∈ B, |b| with hr
  have hrB : r ∉ B := by
    intro hm
    have h1 : |r| ≤ ∑ b ∈ B, |b| := Finset.single_le_sum (f := fun b => |b|)
      (fun b _ => abs_nonneg b) hm
    have h2 : 0 ≤ ∑ b ∈ B, |b| := Finset.sum_nonneg fun b _ => abs_nonneg b
    have h3 : r ≤ |r| := le_abs_self r
    linarith
  have hr0 : 0 < r := by
    have : 0 ≤ ∑ b ∈ B, |b| := Finset.sum_nonneg fun b _ => abs_nonneg b
    linarith
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hz : ∀ z ∈ S, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have htOne : tOne (r : ℂ) = -1 / r := by simp [tOne]
  refine ⟨r, hrc, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hzS h
    apply hrB
    have : (r : ℂ) = -1 / z := by field_simp [hz z hzS]; linear_combination h
    rw [hB]; simp only [Finset.mem_union, Finset.mem_image]
    left; left; left; left; exact ⟨z, hzS, by rw [← this]; simp⟩
  · intro z hzS h
    apply hrB
    have : (r : ℂ) = 1 / z := by field_simp [hz z hzS]; linear_combination -h
    rw [hB]; simp only [Finset.mem_union, Finset.mem_image]
    left; left; left; right; exact ⟨z, hzS, by rw [← this]; simp⟩
  · intro z hzS h
    apply hrB
    rw [htOne] at h
    have : z = (r : ℂ) := by field_simp at h; linear_combination -h
    rw [hB]; simp only [Finset.mem_union, Finset.mem_image]
    left; left; right; exact ⟨z, hzS, by rw [this]; simp⟩
  · intro z hzS h
    apply hrB
    rw [htOne] at h
    have : z = -(r : ℂ) := by field_simp at h; linear_combination h
    rw [hB]; simp only [Finset.mem_union, Finset.mem_image]
    left; right; exact ⟨z, hzS, by rw [this]; simp⟩
  · intro z hzS z' hz'S h
    apply hrB
    rw [ratio_eq_neg_normSq, Complex.normSq_ofReal] at h
    have : -(z' / z) = ((r * r : ℝ) : ℂ) := by
      rw [h]; field_simp [hz z hzS]
    rw [hB]; simp only [Finset.mem_union, Finset.mem_image]
    right
    refine ⟨(z, z'), Finset.mem_product.mpr ⟨hzS, hz'S⟩, ?_⟩
    simp only
    rw [this, Complex.ofReal_re, Real.sqrt_mul_self hr0.le]

/-- **A generic chain can always be extended** (Sec. IV.A: "which generic rotations avoid").
For a generic list `ts` there is a `t₀` with `GenericChain (t₀ :: ts)`: the values of `chain ts`
are nonzero (`chain_card`), so `generic_exists` applies. -/
lemma chain_extend (ts : List ℂ) (h : GenericChain ts) : ∃ t₀ : ℂ, GenericChain (t₀ :: ts) := by
  obtain ⟨t₀, ht⟩ := generic_exists (chain ts) (fun h0 => (chain_card ts h).2 0 h0 rfl)
  exact ⟨t₀, ht, h⟩

/-- **Generic chains of every length** (Sec. IV.A: "which generic rotations avoid, as they keep
every ratio away from `0` and `∞`").  For every `n` there is a list `ts` of `n` numbers with
`GenericChain ts`.  The statement does not say that the lists that fail it form a set of measure
zero; for the numbers of a measurable family of matrices whose failures of a step have measure zero
that is `genericChain_null`, and for the rotations of unit quaternions `nongeneric_layer_null`. -/
theorem genericChain_exists : ∀ n : ℕ, ∃ ts : List ℂ, ts.length = n ∧ GenericChain ts
  | 0 => ⟨[], rfl, trivial⟩
  | n + 1 => by
    obtain ⟨ts, hl, h⟩ := genericChain_exists n
    obtain ⟨t₀, ht⟩ := chain_extend ts h
    exact ⟨t₀ :: ts, by simp [hl], ht⟩

/-- **Every number is the number of a unitary** (Sec. IV.A: "a generic single-qubit unitary").
For every `t₀` the matrix with rows `(1, t₀)/√(1+|t₀|²)` and `(−conj t₀, 1)/√(1+|t₀|²)` is
unitary, and its number for the outcome `1` is `t₀`. -/
theorem unitary_of_t (t₀ : ℂ) :
    ∃ V : Bool → Bool → ℂ, Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ ∧ tOf V true = t₀ := by
  set a : ℝ := (Real.sqrt (1 + Complex.normSq t₀))⁻¹ with ha
  have hpos : 0 < 1 + Complex.normSq t₀ :=
    add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  have ha0 : (a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  have hn : (a : ℂ) ^ 2 * (1 + t₀ * conj t₀) = 1 := by
    rw [Complex.mul_conj]; norm_cast
    rw [ha, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨fun y x => (a : ℂ) * (if y then (if x then 1 else t₀) else (if x then -conj t₀ else 1)),
    ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply] <;> first | linear_combination hn | ring
  · simp only [tOf, ↓reduceIte, Bool.false_eq_true, mul_one]
    field_simp

/-- **The paper's case is met at every number of qubits** (Sec. IV.A: "which generic rotations
avoid, as they keep every ratio away from `0` and `∞`").  For every `n` there are unitary
rotations `U` of the `n` measured qubits and `V` of the last with
`GenericChain (tOf V true :: tList n U)`: the hypotheses of `cluster_state_conditions` hold
together.  The statement does not say that the rotations that fail the conditions form a set of
measure zero; for the rotations of unit quaternions, in the unit sphere's measure, that is
`nongeneric_layer_null`. -/
theorem generic_unitaries_exist : ∀ n : ℕ, ∃ (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ),
    (∀ i, Matrix.of (U i) ∈ Matrix.unitaryGroup Bool ℂ) ∧
    Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ ∧ GenericChain (tOf V true :: tList n U)
  | 0 => by
    obtain ⟨t₀, ht⟩ := chain_extend (tList 0 Fin.elim0) trivial
    obtain ⟨V, hV, hVt⟩ := unitary_of_t t₀
    exact ⟨Fin.elim0, V, fun i => i.elim0, hV, hVt ▸ ht⟩
  | n + 1 => by
    obtain ⟨U, V, hU, hV, hg⟩ := generic_unitaries_exist n
    set U' : Fin (n + 1) → Bool → Bool → ℂ := Fin.snoc (α := fun _ => Bool → Bool → ℂ) U V
    have hl : tList (n + 1) U' = tOf V true :: tList n U := by
      simp [U', tList, Fin.snoc_last, Fin.snoc_castSucc]
    obtain ⟨t₀, ht⟩ := chain_extend _ hg
    obtain ⟨W, hW, hWt⟩ := unitary_of_t t₀
    refine ⟨U', W, fun i => ?_, hW, by rw [hl, hWt]; exact ht⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [U'] using hV
    · simpa [U'] using hU j

/-- **A state of every size with the three conditions** (Sec. IV.A: "A linear cluster state with
one layer of generic rotations reaches the same limit").  For every `n` there are rotations
`U` of the `n` measured qubits and `V` of the last, all unitary, whose state of `n + 1` qubits
meets, unfolded, `Condition.all_differ`, `Condition.random_state` and `Condition.normalized`.
The limit itself is `Main.random_state_not_held` and `Main.ceiling_in_step` applied to these
conditions.  The statement does not say that almost every choice of rotations gives such a state;
for the rotations of unit quaternions, in the unit sphere's measure, that is `cluster_state_ae`. -/
theorem cluster_state_exists (n : ℕ) : ∃ (U : Fin n → Bool → Bool → ℂ) (V : Bool → Bool → ℂ),
    (∀ i, Matrix.of (U i) ∈ Matrix.unitaryGroup Bool ℂ) ∧
    Matrix.of V ∈ Matrix.unitaryGroup Bool ℂ ∧
    (∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w, state n U V (j, w) = c * state n U V (k, w)) → j = k) ∧
    (∀ k v, 0 < ‖state n U V (k, v)‖ ^ 2) ∧ ∑ p, ‖state n U V p‖ ^ 2 = 1 := by
  obtain ⟨U, V, hU, hV, hg⟩ := generic_unitaries_exist n
  exact ⟨U, V, hU, hV, cluster_state_conditions n U V hU hV hg⟩

section Measure

open MeasureTheory
open scoped Quaternion

/-! ### Almost every layer of rotations of unit quaternions is generic (Sec. IV.A)

`Weighting.toSphere_isHaarMeasure` shows that the unit sphere's measure `μ.toSphere` of the
quaternions is a Haar measure of the group of unit quaternions, and `quatRotation_invariant` that
composing with a fixed rotation keeps the measure of the rotations. -/

/-- the numbers that fail a step on a set without `0` lie on finitely many points and circles -/
lemma nongeneric_cover (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) :
    ∃ (P : Finset ℂ) (R : Finset ℝ), ∀ t : ℂ, ¬ Generic t S → t ∈ P ∨ ‖t‖ ∈ R := by
  classical
  refine ⟨insert 0 (S.image (fun z => -1 / z) ∪ S.image (fun z => 1 / z) ∪ S.image conj
      ∪ S.image (fun z => -conj z)),
    (S ×ˢ S).image (fun p => Real.sqrt (-(p.2 / p.1)).re), ?_⟩
  intro t ht
  by_contra hno
  obtain ⟨hP, hR⟩ := not_or.mp hno
  apply ht
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
    not_and] at hP hR
  obtain ⟨ht0, ⟨⟨hA, hB⟩, hC⟩, hD⟩ := hP
  have hz : ∀ z ∈ S, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hc0 : conj t ≠ 0 := by
    intro h; apply ht0; simpa using congrArg conj h
  refine ⟨ht0, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hzS h
    apply hA z hzS
    field_simp [hz z hzS]; linear_combination -h
  · intro z hzS h
    apply hB z hzS
    field_simp [hz z hzS]; linear_combination h
  · intro z hzS h
    apply hC z hzS
    unfold tOne at h
    have : conj t = z := by field_simp at h; linear_combination h
    rw [← this, Complex.conj_conj]
  · intro z hzS h
    apply hD z hzS
    unfold tOne at h
    have : conj t = -z := by field_simp at h; linear_combination h
    rw [show z = -conj t by rw [this, neg_neg], map_neg, Complex.conj_conj, neg_neg]
  · intro z hzS z' hz'S h
    apply hR (z, z') (Finset.mem_product.mpr ⟨hzS, hz'S⟩)
    rw [ratio_eq_neg_normSq] at h
    have : -(z' / z) = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      rw [h, Complex.sq_norm]; field_simp [hz z hzS]
    simp only
    rw [this, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg t)]

/-- finitely many points and circles about `0` of `ℂ` have Lebesgue measure zero -/
lemma points_circles_null (P : Finset ℂ) (R : Finset ℝ) :
    volume {t : ℂ | t ∈ P ∨ ‖t‖ ∈ R} = 0 := by
  have : {t : ℂ | t ∈ P ∨ ‖t‖ ∈ R} = (P : Set ℂ) ∪ ⋃ r ∈ (R : Set ℝ), Metric.sphere 0 r := by
    ext t; simp
  rw [this]
  refine measure_union_null (P.finite_toSet.measure_zero _) ?_
  exact (measure_biUnion_null_iff R.countable_toSet).2
    fun r _ => Measure.addHaar_sphere _ _ _

/-- the `b` for which `b / a` is not generic on a set without `0` have Lebesgue measure zero, at
`a ≠ 0`: the slice at `a` of the set of pairs that the proof of `nongeneric_rotation_null` shows
null -/
lemma nongeneric_slice_null (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) (a : ℂ) (ha : a ≠ 0) :
    volume {b : ℂ | ¬ Generic (b / a) S} = 0 := by
  classical
  obtain ⟨P, R, h⟩ := nongeneric_cover S h0
  refine measure_mono_null (fun b hb => ?_) (points_circles_null (P.image (· * a))
    (R.image (· * ‖a‖)))
  rcases h _ hb with h1 | h1
  · left; exact Finset.mem_image.mpr ⟨b / a, h1, div_mul_cancel₀ b ha⟩
  · right
    refine Finset.mem_image.mpr ⟨‖b / a‖, h1, ?_⟩
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]

/-- **The numbers that fail a step have measure zero** (Sec. IV.A: "which generic rotations avoid,
as they keep every ratio away from `0` and `∞`").  For a finite set `S` of nonzero values, the
numbers `t₀` that are not generic on `S` in the tree's sense (`Generic t₀ S`) have Lebesgue measure
zero in `ℂ`.  The condition `ne` fails only at `t₀ = 0`, and `den₀`, `num₀`, `den₁` and `num₁` only
at the points `−1/z`, `1/z`, `conj z` and `−conj z` for `z ∈ S`; `noCollision` only where
`|t₀|² = −z'/z` (`ratio_eq_neg_normSq`), on a circle about `0`.  The condition `0 ∉ S` is needed: on
a set that holds `0` no `t₀` is generic, since `noCollision` fails at `z = z′ = 0`.  The statement
is about the numbers; the rotations are measured in `nongeneric_rotation_null`. -/
theorem nongeneric_null (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) :
    volume {t : ℂ | ¬ Generic t S} = 0 := by
  simpa using nongeneric_slice_null S h0 1 one_ne_zero

/-- `Generic` on the values of a finite family, written over the indices of the family -/
lemma generic_image_iff {ι : Type*} [Fintype ι] (t : ℂ) (f : ι → ℂ) :
    Generic t (univ.image f) ↔ t ≠ 0 ∧ (∀ k, 1 + t * f k ≠ 0) ∧ (∀ k, 1 - t * f k ≠ 0) ∧
      (∀ k, 1 + tOne t * f k ≠ 0) ∧ (∀ k, 1 - tOne t * f k ≠ 0) ∧
      ∀ k k', f k' ≠ t / tOne t * f k := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, fun k => h2 _ (mem_image_of_mem _ (mem_univ k)),
      fun k => h3 _ (mem_image_of_mem _ (mem_univ k)),
      fun k => h4 _ (mem_image_of_mem _ (mem_univ k)),
      fun k => h5 _ (mem_image_of_mem _ (mem_univ k)),
      fun k k' => h6 _ (mem_image_of_mem _ (mem_univ k)) _ (mem_image_of_mem _ (mem_univ k'))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; obtain ⟨k, -, rfl⟩ := mem_image.mp hz; exact h2 k
    · intro z hz; obtain ⟨k, -, rfl⟩ := mem_image.mp hz; exact h3 k
    · intro z hz; obtain ⟨k, -, rfl⟩ := mem_image.mp hz; exact h4 k
    · intro z hz; obtain ⟨k, -, rfl⟩ := mem_image.mp hz; exact h5 k
    · intro z hz z' hz'
      obtain ⟨k, -, rfl⟩ := mem_image.mp hz
      obtain ⟨k', -, rfl⟩ := mem_image.mp hz'
      exact h6 k k'

/-- `tOne` of a measurable number is measurable -/
lemma measurable_tOne {Y : Type*} [MeasurableSpace Y] {τ : Y → ℂ} (hτ : Measurable τ) :
    Measurable fun p => tOne (τ p) := by
  unfold tOne
  exact measurable_const.div (Complex.continuous_conj.measurable.comp hτ)

/-- the parameters at which a measurable number is generic on finitely many measurable values form a
measurable set -/
lemma measurableSet_generic {Y : Type*} [MeasurableSpace Y] {ι : Type*} [Fintype ι]
    {τ : Y → ℂ} (hτ : Measurable τ) {f : ι → Y → ℂ} (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p | Generic (τ p) (univ.image fun k => f k p)} := by
  simp only [generic_image_iff]
  have h1 := measurable_tOne hτ
  refine measurableSet_setOfPred.mpr ?_
  refine Measurable.and (hτ.eq measurable_const).not ?_
  refine Measurable.and (Measurable.forall fun k => ?_) ?_
  · exact ((measurable_const.add (hτ.mul (hf k))).eq measurable_const).not
  refine Measurable.and (Measurable.forall fun k => ?_) ?_
  · exact ((measurable_const.sub (hτ.mul (hf k))).eq measurable_const).not
  refine Measurable.and (Measurable.forall fun k => ?_) ?_
  · exact ((measurable_const.add (h1.mul (hf k))).eq measurable_const).not
  refine Measurable.and (Measurable.forall fun k => ?_) ?_
  · exact ((measurable_const.sub (h1.mul (hf k))).eq measurable_const).not
  refine Measurable.forall fun k => Measurable.forall fun k' => ?_
  exact ((hf k').eq ((hτ.div h1).mul (hf k))).not

/-- `moebius` of measurable numbers is measurable -/
lemma measurable_moebius {Y : Type*} [MeasurableSpace Y] {τ g : Y → ℂ} (hτ : Measurable τ)
    (hg : Measurable g) : Measurable fun p => moebius (τ p) (g p) := by
  unfold moebius
  exact (measurable_const.sub (hτ.mul hg)).div (measurable_const.add (hτ.mul hg))

/-- the values of a chain are the values, over the `2^n` joint outcomes, of functions that are
measurable in the numbers, for every list of numbers, generic or not -/
lemma chain_eq_image {Y : Type*} [MeasurableSpace Y] (n : ℕ)
    (U : Y → Fin n → Bool → Bool → ℂ) (hU : ∀ i, Measurable fun p => tOf (U p i) true) :
    ∃ g : (Fin n → Bool) → Y → ℂ, (∀ y, Measurable (g y)) ∧
      ∀ p, chain (tList n (U p)) = univ.image fun y => g y p :=
  match n, U, hU with
  | 0, U, _ => ⟨fun _ _ => 1, fun _ => measurable_const, fun p => by simp [tList, chain]⟩
  | n + 1, U, hU => by
    obtain ⟨g, hg, he⟩ := chain_eq_image n (fun p i => U p i.castSucc) (fun i => hU _)
    refine ⟨fun y p => if y (Fin.last n)
        then moebius (tOf (U p (Fin.last n)) true) (g (fun i => y i.castSucc) p)
        else moebius (tOne (tOf (U p (Fin.last n)) true)) (g (fun i => y i.castSucc) p),
      fun y => ?_, fun p => ?_⟩
    · by_cases h : y (Fin.last n)
      · simp only [h, ↓reduceIte]
        exact measurable_moebius (hU _) (hg _)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact measurable_moebius (measurable_tOne (hU _)) (hg _)
    · simp only [tList, chain]
      rw [he p]
      ext w
      simp only [step, mem_union, mem_image, mem_univ, true_and]
      constructor
      · rintro (⟨z, ⟨y, rfl⟩, rfl⟩ | ⟨z, ⟨y, rfl⟩, rfl⟩)
        · exact ⟨Fin.snoc (α := fun _ => Bool) y true, by simp⟩
        · exact ⟨Fin.snoc (α := fun _ => Bool) y false, by simp⟩
      · rintro ⟨y, rfl⟩
        by_cases h : y (Fin.last n)
        · left; exact ⟨_, ⟨fun i => y i.castSucc, rfl⟩, by simp [h]⟩
        · right; exact ⟨_, ⟨fun i => y i.castSucc, rfl⟩, by simp [h]⟩

/-- the parameters at which the numbers of a measurable family of matrices form a generic
chain form a measurable set -/
lemma measurableSet_genericChain {Y : Type*} [MeasurableSpace Y] (n : ℕ)
    (U : Y → Fin n → Bool → Bool → ℂ) (hU : ∀ i, Measurable fun p => tOf (U p i) true) :
    MeasurableSet {p | GenericChain (tList n (U p))} :=
  match n, U, hU with
  | 0, U, _ => by simp [tList, GenericChain]
  | n + 1, U, hU => by
    obtain ⟨g, hg, he⟩ := chain_eq_image n (fun p i => U p i.castSucc) (fun i => hU _)
    have h1 := measurableSet_generic (hU (Fin.last n)) hg
    have h2 := measurableSet_genericChain n (fun p i => U p i.castSucc) (fun i => hU _)
    have : {p | GenericChain (tList (n + 1) (U p))}
        = {p | Generic (tOf (U p (Fin.last n)) true) (univ.image fun y => g y p)}
          ∩ {p | GenericChain (tList n fun i => U p i.castSucc)} := by
      ext p
      simp only [tList, GenericChain, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [he p]
    rw [this]
    exact h1.inter h2

/-- **Almost every family of matrices gives a generic chain** (Sec. IV.A).  Let `M x` be a matrix
for each point `x` of a space with a σ-finite measure `σ`, with a number `tOf (M x) true` measurable
in `x` (`hM`), and let the `x` whose number fails one step on any finite set of nonzero values have
measure zero (`hstep`).  Then the `n`-tuples `x` of points whose numbers are not a generic chain,
`¬ GenericChain (tList n fun i => M (x i))`, have measure zero in the product measure.  The proof
takes the last coordinate out (`measurePreserving_piFinSuccAbove`) and applies Fubini's theorem: for
every tuple of the other coordinates outside a set of measure zero, the chain has no value `0`
(`chain_card`), so `hstep` makes the slice null.  `hM` is used for the measurability of the set of
tuples, which Fubini's theorem needs (`measurableSet_genericChain`); `σ` σ-finite is what
`measurePreserving_piFinSuccAbove` and Fubini's theorem (`Measure.prod_apply_symm`) ask.  The
statement does not ask that the matrices be unitary. -/
theorem genericChain_null {X : Type*} [MeasurableSpace X] (σ : Measure X) [SigmaFinite σ]
    (M : X → Bool → Bool → ℂ) (hM : Measurable fun x => tOf (M x) true)
    (hstep : ∀ S : Finset ℂ, (0 : ℂ) ∉ S → σ {x | ¬ Generic (tOf (M x) true) S} = 0) :
    ∀ n : ℕ, (Measure.pi fun _ : Fin n => σ)
      {x | ¬ GenericChain (tList n fun i => M (x i))} = 0
  | 0 => by simp [tList, GenericChain]
  | n + 1 => by
    have ih := genericChain_null σ M hM hstep n
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => σ) (Fin.last n)
    set B : Set (X × (Fin n → X)) := {z | ¬ (Generic (tOf (M z.1) true)
      (chain (tList n fun i => M (z.2 i))) ∧ GenericChain (tList n fun i => M (z.2 i)))} with hB
    have hpre : {x : Fin (n + 1) → X | ¬ GenericChain (tList (n + 1) fun i => M (x i))}
        = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n) ⁻¹' B := by
      ext x
      simp [hB, tList, GenericChain, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
    have hBm : MeasurableSet B := by
      have hU : ∀ i : Fin n, Measurable fun z : X × (Fin n → X) => tOf (M (z.2 i)) true :=
        fun i => hM.comp ((measurable_pi_apply i).comp measurable_snd)
      obtain ⟨g, hg, he⟩ := chain_eq_image n (fun (z : X × (Fin n → X)) i => M (z.2 i)) hU
      have h1 := measurableSet_generic (hM.comp measurable_fst) hg
      have h2 := measurableSet_genericChain n (fun (z : X × (Fin n → X)) i => M (z.2 i)) hU
      have : B = ({z | Generic (tOf (M z.1) true) (univ.image fun y => g y z)}
          ∩ {z | GenericChain (tList n fun i => M (z.2 i))})ᶜ := by
        ext z
        simp only [hB, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
        rw [he z]
      rw [this]
      exact (h1.inter h2).compl
    rw [hpre, hp.measure_preimage_equiv, Measure.prod_apply_symm hBm]
    have hae : (fun x : Fin n → X => σ ((fun x₀ => (x₀, x)) ⁻¹' B))
        =ᵐ[Measure.pi fun _ : Fin n => σ] 0 := by
      have hg : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => σ), GenericChain (tList n fun i => M (x i)) :=
        ae_iff.mpr ih
      filter_upwards [hg] with x hx
      have hS : (0 : ℂ) ∉ chain (tList n fun i => M (x i)) :=
        fun h => (chain_card _ hx).2 0 h rfl
      simpa [hB, hx] using hstep _ hS
    rw [lintegral_congr_ae hae]
    simp

/-- **The rotation of a quaternion** (Sec. IV.A: "a generic single-qubit unitary").  The matrix of
the quaternion `q = a + b j`, with `a = q.re + q.imI · i` and `b = q.imJ + q.imK · i`: the rows
`(a, b)` and `(−conj b, conj a)`, in the tree's convention that `quatRotation q y x` is the
amplitude of the outcome `y` at the bit `x`, with `true` the outcome `1`.  For a unit quaternion it
is special unitary (`quatRotation_specialUnitary`), the matrix of a product is the product of the
matrices (`quatRotation_mul`), so composing with a fixed rotation keeps the measure of the rotations
(`quatRotation_invariant`), and its number is `b / a` (`tOf_quatRotation`).  Every unitary is a
phase times the rotation of a unit quaternion (`unitary_eq_phase_quatRotation`).  The definition
does not ask that `q` be a unit quaternion. -/
noncomputable def quatRotation (q : ℍ) : Bool → Bool → ℂ := fun y x =>
  if y then (if x then ⟨q.re, q.imI⟩ else ⟨q.imJ, q.imK⟩)
  else (if x then -conj ⟨q.imJ, q.imK⟩ else conj ⟨q.re, q.imI⟩)

/-- **The rotation of a unit quaternion is special unitary** (Sec. IV.A: "single-qubit
unitary").  For `‖q‖ = 1`, `Matrix.of (quatRotation q)` lies in the special unitary group: it is
unitary, as `cluster_state_conditions` takes its rotations, and its determinant is
`|a|² + |b|² = ‖q‖² = 1`.  `cluster_state_ae` takes the unitary part. -/
theorem quatRotation_specialUnitary (q : ℍ) (hq : ‖q‖ = 1) :
    Matrix.of (quatRotation q) ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  have hn : q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [hq, mul_one, Quaternion.normSq_def'] at h
    linear_combination h
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, quatRotation, Complex.ext_iff] <;>
      (try constructor) <;> first | linear_combination hn | ring
  · rw [← Matrix.det_reindex_self (finTwoEquiv.symm), Matrix.det_fin_two]
    simp [quatRotation, finTwoEquiv, Complex.ext_iff]
    constructor <;> first | linear_combination hn | ring

/-- the matrix of a product of quaternions is the product of the matrices, at every `q` and `q'` -/
lemma quatRotation_mul (q q' : ℍ) (y x : Bool) :
    quatRotation (q * q') y x = ∑ z, quatRotation q y z * quatRotation q' z x := by
  rw [Fintype.sum_bool]
  cases y <;> cases x <;> apply Complex.ext <;>
    simp [quatRotation] <;> ring

/-- the number of `quatRotation q` for the outcome `1` is `b / a`, with `a = q.re + q.imI · i` and
`b = q.imJ + q.imK · i`; it is `0` in Lean's division where `a = 0` -/
lemma tOf_quatRotation (q : ℍ) :
    tOf (quatRotation q) true = (⟨q.imJ, q.imK⟩ : ℂ) / ⟨q.re, q.imI⟩ := by
  simp [tOf, quatRotation]

/-- a factor `c ≠ 0` common to all entries of a matrix does not change its numbers -/
lemma tOf_smul (V : Bool → Bool → ℂ) (c : ℂ) (hc : c ≠ 0) (y : Bool) :
    tOf (fun y x => c * V y x) y = tOf V y := by
  unfold tOf
  exact mul_div_mul_left _ _ hc

/-- **Every single-qubit unitary is a phase times the rotation of a unit quaternion** (Sec. IV.A: "a
generic single-qubit unitary").  For every unitary matrix `Matrix.of W` there are a phase `c`,
`‖c‖ = 1`, and a unit quaternion `q` with `W y x = c · quatRotation q y x` at every entry, and `W`
has the numbers of `quatRotation q`: `tOf W y = tOf (quatRotation q) y` for both outcomes `y`.  The
proof takes for `c` a square root of the determinant `d`, which has norm `1`; the second row of `W`
is `d` times `(−conj b', conj a')` for the first row `(a', b')`, by the orthogonality of the rows,
the norm of the first row and the determinant; and `c` does not change the numbers (`tOf_smul`).  So
a unitary is generic on a set exactly when its rotation is, since `Generic` and `tList` read a
matrix through its number `tOf _ true` alone.  The statement does not say that `c` and `q` are
unique, and it names no measure. -/
theorem unitary_eq_phase_quatRotation (W : Bool → Bool → ℂ)
    (hW : Matrix.of W ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ (c : ℂ) (q : ℍ), ‖c‖ = 1 ∧ ‖q‖ = 1 ∧ (∀ y x, W y x = c * quatRotation q y x) ∧
      ∀ y, tOf W y = tOf (quatRotation q) y := by
  have h1 : Matrix.of W * star (Matrix.of W) = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have r : ∀ i j, W i true * conj (W j true) + W i false * conj (W j false)
      = if i = j then 1 else 0 := by
    intro i j
    have := congrArg (fun M : Matrix Bool Bool ℂ => M i j) h1
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Matrix.star_apply,
      Matrix.of_apply, Complex.star_def] using this
  have rtt := r true true
  have rtf := r true false
  have rff := r false false
  simp only [↓reduceIte, Bool.true_eq_false] at rtt rtf rff
  set α := W true true
  set β := W true false
  set γ := W false true
  set δ := W false false
  set d := α * δ - β * γ with hd
  have rft : γ * conj α + δ * conj β = 0 := by
    have := congrArg conj rtf
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at this
    linear_combination this
  have hγ : γ = -conj β * d := by
    rw [hd]; linear_combination (-γ) * rtt + α * rft
  have hδ : δ = conj α * d := by
    rw [hd]; linear_combination (-δ) * rtt + β * rft
  have hdd : d * conj d = 1 := by
    rw [hγ, hδ] at rff
    simp only [map_mul, map_neg, Complex.conj_conj] at rff
    linear_combination rff - d * conj d * rtt
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c * c = d :=
    ⟨d ^ ((2 : ℕ)⁻¹ : ℂ), by rw [← sq]; exact Complex.cpow_nat_inv_pow d two_ne_zero⟩
  have hcn : Complex.normSq c = 1 := by
    have h := congrArg Complex.re hdd
    rw [Complex.mul_conj, Complex.ofReal_re, ← hc, Complex.normSq_mul, Complex.one_re] at h
    nlinarith [Complex.normSq_nonneg c]
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj, hcn, Complex.ofReal_one]
  set a := conj c * α
  set b := conj c * β
  have hWe : ∀ y x, W y x = c * quatRotation ⟨a.re, a.im, b.re, b.im⟩ y x := by
    intro y x
    cases y <;> cases x <;> simp only [quatRotation, ↓reduceIte, Bool.false_eq_true,
      Complex.eta]
    · show δ = c * conj a
      rw [hδ, ← hc]; simp only [a, map_mul, Complex.conj_conj]
      ring
    · show γ = c * -conj b
      rw [hγ, ← hc]; simp only [b, map_mul, Complex.conj_conj]
      ring
    · show β = c * b
      simp only [b]; linear_combination (-β) * hcc
    · show α = c * a
      simp only [a]; linear_combination (-α) * hcc
  refine ⟨c, ⟨a.re, a.im, b.re, b.im⟩, ?_, ?_, hWe, ?_⟩
  · have h : ‖c‖ ^ 2 = 1 := by rw [Complex.sq_norm, hcn]
    nlinarith [norm_nonneg c]
  · have hab : Complex.normSq a + Complex.normSq b = 1 := by
      have h := congrArg Complex.re rtt
      simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h
      simp only [a, b, Complex.normSq_mul, Complex.normSq_conj, hcn, one_mul]
      exact h
    have h := Quaternion.normSq_eq_norm_mul_self (⟨a.re, a.im, b.re, b.im⟩ : ℍ)
    rw [Quaternion.normSq_def'] at h
    simp only [Complex.normSq_apply] at hab
    have h2 : ‖(⟨a.re, a.im, b.re, b.im⟩ : ℍ)‖ * ‖(⟨a.re, a.im, b.re, b.im⟩ : ℍ)‖ = 1 := by
      rw [← h]; linear_combination hab
    nlinarith [norm_nonneg (⟨a.re, a.im, b.re, b.im⟩ : ℍ)]
  · have hR : W = fun y x => c * quatRotation ⟨a.re, a.im, b.re, b.im⟩ y x := by
      funext y x; exact hWe y x
    have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
    intro y
    rw [hR, tOf_smul _ c hc0]

/-- the quaternions are the pairs `(a, b)` of complex numbers, `q = a + b j`, as a real vector
space -/
lemma quaternion_pairs : ∃ L : ℍ ≃L[ℝ] ℂ × ℂ,
    ∀ x : ℍ, L x = ((⟨x.re, x.imI⟩ : ℂ), (⟨x.imJ, x.imK⟩ : ℂ)) := by
  let L₀ : ℍ ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun x => ((⟨x.re, x.imI⟩ : ℂ), (⟨x.imJ, x.imK⟩ : ℂ))
      invFun := fun p => ⟨p.1.re, p.1.im, p.2.re, p.2.im⟩
      map_add' := fun x y => by refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp
      map_smul' := fun r x => by refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp
      left_inv := fun x => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  exact ⟨L₀.toContinuousLinearEquiv, fun x => rfl⟩

variable [MeasurableSpace ℍ] [BorelSpace ℍ] (μ : Measure ℍ) [μ.IsAddHaarMeasure]

/-- the number of a quaternion's rotation is a measurable function of the quaternion -/
lemma measurable_tOf_quatRotation : Measurable fun q : ℍ => tOf (quatRotation q) true := by
  obtain ⟨L, hL⟩ := quaternion_pairs
  have h : (fun q : ℍ => tOf (quatRotation q) true) = fun q => (L q).2 / (L q).1 := by
    funext q; rw [tOf_quatRotation, hL]
  rw [h]
  exact (measurable_snd.comp L.continuous.measurable).div
    (measurable_fst.comp L.continuous.measurable)

/-- **Composing with a fixed rotation keeps the measure of the rotations** (Sec. IV.A: "generic
rotations").  For a unit quaternion `q₀` and any set `A` of matrices, the unit quaternions `q` whose
rotation composed with the rotation of `q₀`, the matrix product `quatRotation q₀ · quatRotation q`,
lies in `A` have the measure, in `μ.toSphere`, of those whose rotation lies in `A`.  The composed
matrix is `quatRotation (q₀ q)` (`quatRotation_mul`), so the first set is the preimage of the second
under left multiplication by `q₀` in the group of unit quaternions, which keeps `μ.toSphere`
(`Weighting.toSphere_isMulLeftInvariant`).  So the weighting of the rotations prefers none of them;
it is the weighting in which `nongeneric_layer_null` and `cluster_state_ae` state the paper's
"generic".  The statement composes with the fixed rotation on one side only, the side of the matrix
product on which `quatRotation q₀` stands, and it names no measure on the set of all special unitary
matrices. -/
theorem quatRotation_invariant (q₀ : Metric.sphere (0 : ℍ) 1) (A : Set (Bool → Bool → ℂ)) :
    μ.toSphere {q : Metric.sphere (0 : ℍ) 1 |
        (fun y x => ∑ z, quatRotation (q₀ : ℍ) y z * quatRotation (q : ℍ) z x) ∈ A}
      = μ.toSphere {q : Metric.sphere (0 : ℍ) 1 | quatRotation (q : ℍ) ∈ A} := by
  have h : {q : Metric.sphere (0 : ℍ) 1 |
        (fun y x => ∑ z, quatRotation (q₀ : ℍ) y z * quatRotation (q : ℍ) z x) ∈ A}
      = (fun q => q₀ * q) ⁻¹' {q : Metric.sphere (0 : ℍ) 1 | quatRotation (q : ℍ) ∈ A} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.unitSphere.coe_mul]
    have : (fun y x => ∑ z, quatRotation (q₀ : ℍ) y z * quatRotation (q : ℍ) z x)
        = quatRotation ((q₀ : ℍ) * q) := by
      funext y x; exact (quatRotation_mul _ _ y x).symm
    rw [this]
  rw [h, measure_preimage_mul]

/-- **The rotations that fail a step have measure zero** (Sec. IV.A: "which generic rotations avoid,
as they keep every ratio away from `0` and `∞`").  For a finite set `S` of nonzero values, the unit
quaternions `q` whose rotation's number `tOf (quatRotation q) true` is not generic on `S` have
measure zero in `μ.toSphere`, the measure that a Haar measure `μ` of `ℍ` gives the unit sphere, a
Haar measure of the group of unit quaternions (`Weighting.toSphere_isHaarMeasure`).  The proof: the
measure of a measurable set of the sphere is `finrank ℝ ℍ` times `μ` of its cone of radii in
`(0, 1)` (`Measure.toSphere_apply'`); the number `b / a` does not change when `q` is multiplied by a
positive real, so the cone lies in the set of the quaternions `a + b j` with `b / a` not generic;
carried to `ℂ × ℂ`, where `μ` becomes a Haar measure and so gives measure zero to every set of
Lebesgue measure zero, that set has Lebesgue measure zero by Fubini's theorem, its slice at each
`a ≠ 0` being null (`nongeneric_slice_null`) and `a = 0` a point.  The condition `0 ∉ S` is needed:
on a set that holds `0` no rotation is generic. -/
theorem nongeneric_rotation_null (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) :
    μ.toSphere
      {q : Metric.sphere (0 : ℍ) 1 | ¬ Generic (tOf (quatRotation (q : ℍ)) true) S} = 0 := by
  classical
  obtain ⟨L, hL⟩ := quaternion_pairs
  set D : Set (ℂ × ℂ) := {p | ¬ Generic (p.2 / p.1) S} with hD
  have hDm : MeasurableSet D := by
    have h := measurableSet_generic (Y := ℂ × ℂ) (ι := S) (measurable_snd.div measurable_fst)
      (f := fun k _ => (k : ℂ)) (fun _ => measurable_const)
    simp only [Finset.univ_eq_attach, Finset.attach_image_val] at h
    exact h.compl
  have hD0 : ((volume : Measure ℂ).prod (volume : Measure ℂ)) D = 0 := by
    rw [Measure.measure_prod_null hDm]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with a ha
    exact nongeneric_slice_null S h0 a ha
  have hC : ∀ x : ℍ, tOf (quatRotation x) true = (L x).2 / (L x).1 := fun x => by
    rw [tOf_quatRotation, hL]
  have hLD : μ (L ⁻¹' D) = 0 := by
    rw [← Measure.map_apply L.continuous.measurable hDm]
    exact Measure.absolutelyContinuous_isAddHaarMeasure (μ.map L) _ hD0
  have hs : MeasurableSet
      {q : Metric.sphere (0 : ℍ) 1 | ¬ Generic (tOf (quatRotation (q : ℍ)) true) S} := by
    have : {q : Metric.sphere (0 : ℍ) 1 | ¬ Generic (tOf (quatRotation (q : ℍ)) true) S}
        = (Subtype.val) ⁻¹' (L ⁻¹' D) := by
      ext q; simp [hD, hC]
    rw [this]
    exact measurable_subtype_coe (L.continuous.measurable hDm)
  rw [Measure.toSphere_apply' μ hs]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ hLD)
  intro y hy
  obtain ⟨r, hr, x, ⟨q, hq, rfl⟩, rfl⟩ := Set.mem_smul.mp hy
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  simp only [Set.mem_preimage, hD, Set.mem_ofPred_eq, map_smul, Prod.smul_fst, Prod.smul_snd,
    Complex.real_smul]
  rw [mul_div_mul_left _ _ hr0, ← hC]
  exact hq

/-- **The layers of rotations that are not generic have measure zero** (Sec. IV.A: "Rotate each
qubit of a linear cluster state of `N` qubits by a generic single-qubit unitary").  Each of `n`
qubits is rotated by `quatRotation (q i)`, the special unitary matrix of a unit quaternion `q i`.
In the product over the qubits of the unit sphere's measure `μ.toSphere` of the quaternions, a Haar
measure of the group of unit quaternions (`Weighting.toSphere_isHaarMeasure`), the `n`-tuples of
rotations whose numbers are not a generic chain, `¬ GenericChain (tList n fun i => quatRotation (q
i))`, have measure zero.  It is `genericChain_null` with `nongeneric_rotation_null` for each step.
This is what the paper's "generic rotations" means.  The statement weights the rotations
`quatRotation q`.  A unitary is a phase times such a rotation and has its numbers
(`unitary_eq_phase_quatRotation`); the statement names no measure on the phases or on the full
unitary group. -/
theorem nongeneric_layer_null (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ.toSphere)
      {q : Fin n → Metric.sphere (0 : ℍ) 1 |
        ¬ GenericChain (tList n fun i => quatRotation (q i : ℍ))} = 0 :=
  genericChain_null μ.toSphere (fun q => quatRotation (q : ℍ))
    (measurable_tOf_quatRotation.comp measurable_subtype_coe)
    (fun S h0 => nongeneric_rotation_null μ S h0) n

/-- **Almost every layer of rotations gives the three conditions** (Sec. IV.A: "A linear cluster
state with one layer of generic rotations reaches the same limit").  Rotate the `n` measured qubits
by `quatRotation (q i)` for `i < n` and the last qubit by `quatRotation (q (Fin.last n))`, the
special unitary matrices of `n + 1` unit quaternions.  For almost every choice of the quaternions,
in the product over the `n + 1` qubits of the unit sphere's measure `μ.toSphere`, a Haar measure of
the group of unit quaternions (`Weighting.toSphere_isHaarMeasure`), the state of `n + 1` qubits
meets, unfolded, `Condition.all_differ`, `Condition.random_state` and `Condition.normalized`, as in
`cluster_state_conditions`.  It follows from `nongeneric_layer_null (n + 1)`, whose list
`tList (n + 1)` is the list `tOf V true :: tList n U` of `cluster_state_conditions`, with the
unitary part of `quatRotation_specialUnitary`.  The limit itself is `Main.random_state_not_held` and
`Main.ceiling_in_step` applied to these conditions.  The statement names no measure on the phases or
on the full unitary group. -/
theorem cluster_state_ae (n : ℕ) :
    ∀ᵐ q ∂(Measure.pi fun _ : Fin (n + 1) => μ.toSphere),
      (∀ j k, (∃ c : ℂ, c ≠ 0 ∧ ∀ w,
        state n (fun i => quatRotation (q i.castSucc : ℍ))
            (quatRotation (q (Fin.last n) : ℍ)) (j, w)
          = c * state n (fun i => quatRotation (q i.castSucc : ℍ))
            (quatRotation (q (Fin.last n) : ℍ)) (k, w)) → j = k) ∧
      (∀ k v, 0 < ‖state n (fun i => quatRotation (q i.castSucc : ℍ))
        (quatRotation (q (Fin.last n) : ℍ)) (k, v)‖ ^ 2) ∧
      ∑ p, ‖state n (fun i => quatRotation (q i.castSucc : ℍ))
        (quatRotation (q (Fin.last n) : ℍ)) p‖ ^ 2 = 1 := by
  have h := nongeneric_layer_null μ (n + 1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with q hq
  simp only [not_not] at hq
  have hu : ∀ i, Matrix.of (quatRotation (q i : ℍ)) ∈ Matrix.unitaryGroup Bool ℂ := fun i =>
    (Matrix.mem_specialUnitaryGroup_iff.mp
      (quatRotation_specialUnitary _ (mem_sphere_zero_iff_norm.mp (q i).2))).1
  exact cluster_state_conditions n _ _ (fun i => hu _) (hu _) hq

end Measure

end Register.Cluster
