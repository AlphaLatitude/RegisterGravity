import RegisterGravity
/-! # Which declarations does a result, a certified number, a model or a statement of the paper reach?

The README says that every name of the ledger is reached by a result of `Main.lean`, a certified
number or a model, or is a statement of the paper proved where it stands.  This script
follows, from four sets of roots, the constants that each declaration's type and value use, within
the package:
* `MAIN`: the theorems of `Main.lean`;
* `NUM`: the theorems of `Numerics.lean`, the certified numbers;
* `MODEL`: the declarations of `Models.lean`, every declaration whose name ends in `model`,
  `Reg.hypotheses_consistent`, and `Qubit.Tick.ofPhase`, the tick of any phase;
* `PAPER`: the statements of the paper that are proved where they stand and not restated in
  `Main.lean`, named below with the place where the paper states each.
It prints every name of `Ledger.lean` with the first set that reaches it, `MAIN`, `NUM`, `MODEL`,
`PAPER` or `NONE`, and every other declaration of the package that none reaches, the constants
that Lean generates included, but for those with an internal name (a part that begins with an
underscore, as the auxiliary proofs have).  A line `LEDGER NONE` or `REACH MISSING-ROOT` is a
failure: the continuous integration runs the script and fails on either.  Run from the package
directory, after `lake build`: `lake env lean scripts/Reach.lean`. -/
open Lean Elab Command

/-- the statements of the paper proved where they stand -/
def paperRoots : Array Name := #[
  -- Sec. IV.A, the linear cluster state with one layer of generic rotations
  `Register.Cluster.chain_card, `Register.Cluster.step_card, `Register.Cluster.step_ne_zero,
  `Register.Cluster.moebius_injOn, `Register.Cluster.moebius_collision,
  `Register.Cluster.moebius_ne_zero, `Register.Cluster.ratio_eq_neg_normSq,
  -- the derivation of that state: "a linear cluster state of `N` qubits", its form "In the
  -- last qubit", the recursion of the ratio and the two numbers of a rotation, the chain of
  -- the maps from `r₁ = 1` ("each joint outcome gives its own chain of these maps"), "which
  -- generic rotations avoid, as they keep every ratio away from 0 and ∞", the different
  -- conditional states "with a probability strictly between 0 and 1", the state normalized,
  -- "A linear cluster state with one layer of generic rotations reaches the same limit", and
  -- generic unitary rotations at every number of qubits; and the rotations that are not generic,
  -- of measure zero: in the numbers, "which generic rotations avoid, as they keep every ratio
  -- away from 0 and ∞", "a generic single-qubit unitary" as a phase times the rotation of a
  -- unit quaternion, "generic rotations" in a measure that composing with a fixed rotation
  -- keeps, and "A linear cluster state with one layer of generic rotations reaches the same
  -- limit" for almost every layer
  `Register.Cluster.lineSign_eq_clusterSign,
  `Register.Cluster.lineSign_snoc,
  `Register.Cluster.amp_succ_true,
  `Register.Cluster.ratio_zero,
  `Register.Cluster.ratio_succ,
  `Register.Cluster.tOf_false,
  `Register.Cluster.amp_true_ne_zero_ratio_mem,
  `Register.Cluster.amp_pos,
  `Register.Cluster.ratio_injective,
  `Register.Cluster.image_ratio,
  `Register.Cluster.amp_all_differ,
  `Register.Cluster.rotated_all_differ,
  `Register.Cluster.rotated_amp_pos,
  `Register.Cluster.state_all_differ,
  `Register.Cluster.state_pos,
  `Register.Cluster.state_cond_lt,
  `Register.Cluster.state_normalized,
  `Register.Cluster.unitary_conditions,
  `Register.Cluster.generic_last,
  `Register.Cluster.cluster_state_conditions,
  `Register.Cluster.generic_exists,
  `Register.Cluster.chain_extend,
  `Register.Cluster.genericChain_exists,
  `Register.Cluster.unitary_of_t,
  `Register.Cluster.generic_unitaries_exist,
  `Register.Cluster.cluster_state_exists,
  `Register.Cluster.nongeneric_null,
  `Register.Cluster.unitary_eq_phase_quatRotation,
  `Register.Cluster.quatRotation_invariant,
  `Register.Cluster.cluster_state_ae,
  -- Sec. IV.A, "A state of the Greenberger–Horne–Zeilinger type escapes it, with two joint
  -- outcomes and blocks of fraction 0 or 1, one cell each."
  `Register.Capacity.ghz_held, `Register.Capacity.ghz_held_long,
  -- Sec. IV.A and Appendix A, "the lightest fraction `f` of the outcomes carries the
  -- probability": two sets of lightest outcomes of one size carry one weight
  `Register.Pairing.lightest_sum_eq,
  -- Sec. V, "A random state whose conditional probabilities and phases are resolved that
  -- finely needs `2^{N−1}r ≤ L`", for blocks that can show the fraction `1/r`
  `Register.Pairing.ceiling_resolved,
  -- Sec. IV.D, "The manifold puts him at the center of a two-sphere of area `4πR_Λ²`, each of
  -- its great circles a closed geodesic of a ring's length."
  `TwoCells.horizon_great_circles,
  -- Sec. II, a place counted along a string's own sense is the same with the ring reversed (the
  -- one factor of the free tick, the same in either sense, is `Main.free_tick_factor`, and the
  -- tick as that factor times the identity enters `Main.string_energy`)
  `Register.Strings.own_reverse,
  -- Sec. IV.E, the mean energy in equal steps and the global phase's mean decrease, a radian a lap
  `Register.Law.gibbsLadder_eq, `Register.Law.gibbsLadder_within_step, `Register.Reg.string_tick,
  -- Sec. IV.C, the carriers' share in finite form, and Eq. (law)
  `Register.Law.share_of_equipartition, `Register.Reg.law,
  -- Sec. IV.C, the first equality of Eq. (Lgal): `L` from the scale `a₀`
  `Register.Reg.L_from_a0,
  -- Sec. IV.C, "Consider a state of unit amplitude that a tick turns by `Δ` against the body's
  -- phase, and to which the tick adds the smaller amplitude `h/L` at the body's phase.  It has a
  -- phase against the body's that the tick leaves unchanged exactly when `Δ` is within
  -- `arcsin(h/L)` of a whole number of turns, as the Lean files prove.", with the condition at every turn that
  -- gives it, for a turn `Δ` and an amplitude added at a fixed phase, and the tick against the
  -- body's phase read as that case, with `Δ` the slip of the string against the body
  `Register.Law.steady_phase_iff_turns, `Register.Law.steady_phase_all_turns,
  `Register.Law.keepsAgainstBody_iff, `Register.Law.keepsAgainstBody_either,
  -- Sec. IV.C, the phase of a unit state under one tick, at every phase: which phases the tick
  -- keeps, the way in which the phase moves where the added amplitude is smaller than the size
  -- of the sine of the turn, `ε < |sin Δ|`, and the approach to the kept phase inside the range,
  -- away from its edge, where `|sin Δ| < ε` and `cos Δ > 0`: "Where the slip per tick is
  -- larger, the global phase slips at every tick and the string takes no phase from the body."
  -- "Where it is smaller, the ticks draw the global phase to a phase that they leave unchanged,
  -- as the Lean files also prove."  Of the first sentence the files prove that the tick keeps no
  -- phase at any turn outside the range, and that the phase moves the same way at every tick
  -- where the added amplitude is smaller than the size of the sine of the turn, `ε < |sin Δ|`.
  -- The convergence is proved inside the range, away from its edge.  Neither the way the phase
  -- moves nor the convergence is stated at the edge of the range, `|sin Δ| = ε` with
  -- `cos Δ > 0`, where the tick keeps a phase, or at the turns within `arcsin ε` of an odd number of half turns, which are outside the
  -- range and where the tick keeps no phase.  The result `Main.phase_under_tick`
  -- states the two parts for a string of the register, and `Main.phase_against_body` states them
  -- for the string's phase against the body.
  `Register.Law.tick_components, `Register.Law.tick_turn, `Register.Law.tick_polar,
  `Register.Law.keepsPhaseAt_iff, `Register.Law.keepsPhase_iff_kept, `Register.Law.phase_slips,
  `Register.Law.kept_phases, `Register.Law.phase_drawn, `Register.Law.tickPhase_spec,
  `Register.Law.tick_between, `Register.Law.tick_converges, `Register.Law.tick_contracts,
  -- Sec. IV.A, which states a pairing shows exactly, most product states not among them, the
  -- pairing not fixed by the strings, the probability of a joint outcome as the product of the
  -- frequencies on its blocks, what a block resolves, the state from the strings and their
  -- blocks' phases, and what a sample sees
  `Register.Pairing.shown_exactly_iff, `Register.Pairing.most_products_not_shown,
  `Register.Pairing.pairing_not_fixed, `Register.Pairing.freq_chain,
  `Register.Pairing.block_resolution,
  `Register.Pairing.state_of_strings, `Register.Pairing.sample_outcomes_le,
  -- Sec. IV.A, the conditional states of a product state, of a cluster state, of a stabilizer
  -- measurement, and of a state that depends on the earlier qubits through a count, and a
  -- string with room for them
  `Register.Conditional.card_product_states_le_one, `Register.Conditional.clusterSign_eq,
  `Register.Conditional.factor_depends, `Register.Conditional.card_cluster_states_le_two,
  `Register.Conditional.stabilizer_bit, `Register.Conditional.card_stab_states_le_two,
  `Register.Conditional.card_states_by_count, `Register.Conditional.two_cells_fit,
  `Register.Conditional.room_holds, `Register.Conditional.stabilizer_held,
  `Register.Conditional.product_one_state,
  -- Sec. II, the strings not yet scattered, and the two radii near the observer
  `Register.Strings.unscattered, `Register.Reg.radii_agree,
  -- Sec. IV.B, an accelerated observer's own horizon
  `Register.Reg.La_lt_L,
  -- Sec. IV.C, the two points where a ring crosses a sphere, its two receiving cells
  `Crossing.two_crossings,
  -- Sec. II, "A ring with a point inside a sphere smaller than the horizon also has one
  -- outside, the antipode of that point, so it crosses the sphere's surface"
  `Crossing.antipode_outside,
  -- Sec. IV.A, "a product state of `N` qubits, each in a superposition, is such a state"
  `Register.Conditional.product_all_occur,
  -- Sec. II, "An opposite lies halfway around a ring of `L` cells, so `L` is even.", from the
  -- numbering of the rings (`Main.register_even` proves the same from the clauses on incidence)
  `Horizon.Positions.even_of_halfway,
  -- Sec. II, the one bit of a free string: two configurations of unequal energies would hold less
  -- than one bit in their thermal state (the paper's -6-38-75 stated a form of this in Sec. IV.C;
  -- the present paper states the direct form only)
  `Register.Qubit.entropy_lt_of_energies_ne,
  -- Secs. III and IV.D, the limit up to which the solution with a mass has a horizon
  `Register.Reg.horizon_limit,
  -- Secs. IV.C and IV.E, the matter a string holds on average, and the split of a string's energy,
  -- which is not string by string
  `Register.Reg.matter_eq, `Register.Reg.split_not_stringwise]

def reachClosure (env : Environment) (inPkg : Name → Bool) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for m in ci.getUsedConstantsAsSet.toList do
      if inPkg m && !seen.contains m then stack := stack.push m
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => Name.anonymous
  let inPkg (n : Name) : Bool := (`RegisterGravity).isPrefixOf (modOf n)
  for n in paperRoots do
    unless env.contains n do logInfo m!"REACH MISSING-ROOT {n}"
  let mut main : Array Name := #[]
  let mut num : Array Name := #[]
  let mut model : Array Name := #[`Register.Qubit.Tick.ofPhase]
  let mut all : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless inPkg n do continue
    if n.isInternal then continue
    all := all.push n
    let isThm := match ci with | .thmInfo _ => true | _ => false
    let last := n.getString!
    if modOf n == `RegisterGravity.Main && isThm && (`Register.Main).isPrefixOf n then main := main.push n
    if modOf n == `RegisterGravity.Numerics && isThm then num := num.push n
    if modOf n == `RegisterGravity.Models || last.endsWith "model" || last == "hypotheses_consistent" then
      model := model.push n
  let sMain := reachClosure env inPkg main
  let sNum := reachClosure env inPkg num
  let sModel := reachClosure env inPkg model
  let sPaper := reachClosure env inPkg paperRoots
  logInfo m!"REACH roots: MAIN {main.size}, NUM {num.size}, MODEL {model.size}, PAPER {paperRoots.size}; declarations {all.size}"
  let src ← (IO.FS.readFile "RegisterGravity/Ledger.lean" : IO String)
  let mut ledger : Std.HashSet Name := {}
  let mut cnt : Std.HashMap String Nat := {}
  for line in src.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let nm := (line.drop 14).trim.toName
      ledger := ledger.insert nm
      let tag := if sMain.contains nm then "MAIN" else if sNum.contains nm then "NUM"
        else if sModel.contains nm then "MODEL" else if sPaper.contains nm then "PAPER" else "NONE"
      cnt := cnt.insert tag (cnt.getD tag 0 + 1)
      logInfo m!"LEDGER {tag} {nm} ({modOf nm})"
  for (t, k) in cnt.toList do logInfo m!"REACH ledger {t} {k}"
  let mut nother : Nat := 0
  for n in all do
    if ledger.contains n then continue
    if sMain.contains n || sNum.contains n || sModel.contains n || sPaper.contains n then continue
    let ci := (env.find? n).get!
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
    nother := nother + 1
    logInfo m!"OTHER-UNREACHED {kind} {n} ({modOf n})"
  logInfo m!"REACH other declarations unreached {nother}"
