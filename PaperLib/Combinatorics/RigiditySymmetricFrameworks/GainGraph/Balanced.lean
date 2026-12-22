module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import TauCeti.Combinatorics.Graph.Serre.Path.SpanningTree

import Mathlib.Tactic.Group

/-!
# Gain Graphs: Path-Gain Calculus, Homotopy Descent, Balance, and Spanning-Tree Normalization

Path-group descent, switching invariance of balance, potential characterizations of global
balance, and spanning-tree normalization for `G`-gain graphs on Serre graphs (`TauCeti.SerreGraph`):

1. **Path-gain calculus and homotopy descent**: path-reversal inversion (`pathGain_reverse`),
   invariance under backtrack homotopy (`pathGain_eq_of_homotopic`) and free path reduction
   (`pathGain_reduce`), and fundamental-group descent `IsGainAssignment.pathGroupHom` via
   `PathGroup.lift`.
2. **Switching telescoping and balance invariance**: telescoping of `switchGain` along paths
   (`pathGain_switchGain`), invariance of subset and global balance under potential switching,
   reduced-path balance criteria (`isBalancedOn_iff_reduced`), and universal balance of acyclic
   reversal-closed dart subsets and spanning trees.
3. **Potential characterization and spanning-tree normalization**: full three-way `List.TFAE`
   equivalence between global balance, endpoint-only path-gain dependence, and switching
   equivalence to `1` over arbitrary Serre graphs, together with spanning-tree potentials
   `treePotential`, normalization on tree darts, identification with fundamental based loop gains
   `T.loop v₀ e`, and the co-tree balance criterion.

## Main declarations

* `TauCeti.SerreGraph.IsGainAssignment.pathGain_reverse`,
  `TauCeti.SerreGraph.IsGainAssignment.pathGain_reduce`,
  `TauCeti.SerreGraph.IsGainAssignment.pathGain_eq_of_homotopic`,
  `TauCeti.SerreGraph.IsGainAssignment.pathGroupHom`.
* `TauCeti.SerreGraph.pathGain_switchGain`,
  `TauCeti.SerreGraph.IsGainAssignment.isBalancedOn_iff_reduced`,
  `TauCeti.SerreGraph.IsGainAssignment.isBalancedOn_of_isAcyclic_restrict`.
* `TauCeti.SerreGraph.IsGainAssignment.isBalanced_tfae`,
  `TauCeti.SerreGraph.treePotential`,
  `TauCeti.SerreGraph.IsGainAssignment.switchGain_treePotential_eq_one_of_mem`,
  `TauCeti.SerreGraph.IsGainAssignment.switchGain_treePotential_eq_pathGroupHom_loop`,
  `TauCeti.SerreGraph.IsGainAssignment.isBalanced_iff_forall_notMem_spanningTree`.

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace TauCeti.SerreGraph

section Balanced

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-! ### Path-gain calculus, homotopy descent, and balance invariance -/

variable {Γ} in
/-- Along a reversed path, a gain assignment inverts the path gain. -/
theorem IsGainAssignment.pathGain_reverse {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {a b : Γ.V} (p : Γ.Path a b) :
    Γ.pathGain ψ p.reverse = (Γ.pathGain ψ p)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.Path.reverse, pathGain_comp, pathGain_toPath, pathGain_cons, Γ.reverse_val,
      hψ e.val, ih, mul_inv_rev]

variable {Γ} in
/-- Backtrack-homotopic paths have identical path gains under any gain assignment. -/
theorem IsGainAssignment.pathGain_eq_of_homotopic {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {a b : Γ.V} {p q : Γ.Path a b} (h : Path.Homotopic Γ p q) :
    Γ.pathGain ψ p = Γ.pathGain ψ q :=
  h.weight_eq Γ ψ hψ

variable {Γ} in
/-- Free path reduction preserves the path gain of any gain assignment. -/
theorem IsGainAssignment.pathGain_reduce {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {a b : Γ.V} (p : Γ.Path a b) :
    Γ.pathGain ψ (Path.reduce Γ p) = Γ.pathGain ψ p :=
  (hψ.pathGain_eq_of_homotopic (Path.homotopic_reduce Γ p)).symm

variable {Γ} in
/-- Fundamental-group monodromy homomorphism `PathGroup Γ v₀ →* G` induced by a gain assignment
`ψ`, constructed directly via `PathGroup.lift`. -/
noncomputable def IsGainAssignment.pathGroupHom {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (v₀ : Γ.V) : PathGroup Γ v₀ →* G :=
  PathGroup.lift ψ hψ

variable {Γ} in
/-- Definitional unfolding of `TauCeti.SerreGraph.IsGainAssignment.pathGroupHom`. -/
theorem IsGainAssignment.pathGroupHom_def {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (v₀ : Γ.V) :
    hψ.pathGroupHom v₀ = PathGroup.lift ψ hψ := rfl

variable {Γ} in
/-- Evaluation of `IsGainAssignment.pathGroupHom` on a reduced loop class `c : PathGroup Γ v₀`. -/
theorem IsGainAssignment.pathGroupHom_apply {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (v₀ : Γ.V) (c : PathGroup Γ v₀) :
    hψ.pathGroupHom v₀ c = Γ.pathGain ψ c.toPath :=
  PathGroup.lift_apply ψ hψ c

variable {Γ} in
/-- On the reduced class of a closed path `c`, `IsGainAssignment.pathGroupHom` recovers
`Γ.pathGain ψ c`. -/
@[simp, grind =]
theorem IsGainAssignment.pathGroupHom_ofPath {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    {v₀ : Γ.V} (c : Γ.Path v₀ v₀) :
    hψ.pathGroupHom v₀ (PathGroup.ofPath c) = Γ.pathGain ψ c :=
  PathGroup.lift_ofPath ψ hψ c

/-- Telescoping law for path gains under vertex-potential switching: along `p : u ⟶* v`,
`Γ.pathGain (Γ.switchGain ψ η) p = (η u)⁻¹ * Γ.pathGain ψ p * η v`. -/
@[simp, grind =]
theorem pathGain_switchGain (ψ : Γ.E → G) (η : Γ.V → G) {u v : Γ.V} (p : Γ.Path u v) :
    Γ.pathGain (Γ.switchGain ψ η) p = (η u)⁻¹ * Γ.pathGain ψ p * η v := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rcases e with ⟨e, rfl, rfl⟩
    simp only [pathGain_cons, ih, switchGain_apply]
    group

/-- Along any closed path `c` at `u`, vertex-potential switching conjugates `Γ.pathGain ψ c` by
`η u`. -/
theorem pathGain_switchGain_closed (ψ : Γ.E → G) (η : Γ.V → G) {u : Γ.V} (c : Γ.Path u u) :
    Γ.pathGain (Γ.switchGain ψ η) c = (η u)⁻¹ * Γ.pathGain ψ c * η u :=
  Γ.pathGain_switchGain ψ η c

/-- Balance of any dart subset `S ⊆ Γ.E` is invariant under potential switching. -/
theorem isBalancedOn_switchGain_iff (ψ : Γ.E → G) (η : Γ.V → G) (S : Set Γ.E) :
    Γ.IsBalancedOn (Γ.switchGain ψ η) S ↔ Γ.IsBalancedOn ψ S := by
  refine ⟨fun h u c hc ↦ ?_, fun h u c hc ↦ ?_⟩
  · have hsw := h u c hc
    rw [pathGain_switchGain] at hsw
    calc
      Γ.pathGain ψ c = η u * ((η u)⁻¹ * Γ.pathGain ψ c * η u) * (η u)⁻¹ := by group
      _ = η u * 1 * (η u)⁻¹ := by rw [hsw]
      _ = 1 := by group
  · rw [pathGain_switchGain, h u c hc]; group

/-- Global balance is invariant under potential switching. -/
theorem isBalanced_switchGain_iff (ψ : Γ.E → G) (η : Γ.V → G) :
    Γ.IsBalanced (Γ.switchGain ψ η) ↔ Γ.IsBalanced ψ :=
  Γ.isBalancedOn_switchGain_iff ψ η Set.univ

variable {Γ} in
/-- Switching-equivalent dart labellings have the same balanced dart sets. -/
theorem IsSwitchingEquiv.isBalancedOn_iff {ψ₁ ψ₂ : Γ.E → G}
    (h : Γ.IsSwitchingEquiv ψ₁ ψ₂) (S : Set Γ.E) :
    Γ.IsBalancedOn ψ₁ S ↔ Γ.IsBalancedOn ψ₂ S := by
  rcases h with ⟨η, rfl⟩
  exact (Γ.isBalancedOn_switchGain_iff ψ₁ η S).symm

variable {Γ} in
/-- Global balance is preserved across switching equivalence. -/
theorem IsSwitchingEquiv.isBalanced_iff {ψ₁ ψ₂ : Γ.E → G}
    (h : Γ.IsSwitchingEquiv ψ₁ ψ₂) :
    Γ.IsBalanced ψ₁ ↔ Γ.IsBalanced ψ₂ :=
  h.isBalancedOn_iff Set.univ

variable {Γ} in
/-- Reduced-path criterion for subset balance: for any dart set `S ⊆ Γ.E` (not necessarily
reversal-closed), `S` is `ψ`-balanced if and only if every reduced closed path supported in `S`
has gain `1`. -/
theorem IsGainAssignment.isBalancedOn_iff_reduced {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (S : Set Γ.E) :
    Γ.IsBalancedOn ψ S ↔
      ∀ (u : Γ.V) (c : Γ.Path u u),
        Path.IsReduced Γ c → (∀ e ∈ Path.darts Γ c, e ∈ S) → Γ.pathGain ψ c = 1 := by
  constructor
  · intro h u c hred hc
    have hred_eq : Path.reduce Γ c = c := Path.reduce_eq_self_of_isReduced Γ c hred
    rw [← hred_eq]
    exact h u (Path.reduce Γ c) fun e he ↦ hc e ((Path.darts_reduce_sublist Γ c).subset he)
  · intro h u c hc
    rw [← hψ.pathGain_reduce c]
    exact h u (Path.reduce Γ c) (Path.isReduced_reduce Γ c) fun e he ↦
      hc e ((Path.darts_reduce_sublist Γ c).subset he)

variable {Γ} in
/-- Global balance is equivalent to triviality on all reduced closed paths. -/
theorem IsGainAssignment.isBalanced_iff_reduced {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    Γ.IsBalanced ψ ↔
      ∀ (u : Γ.V) (c : Γ.Path u u), Path.IsReduced Γ c → Γ.pathGain ψ c = 1 := by
  rw [isBalanced_iff_isBalancedOn_univ, hψ.isBalancedOn_iff_reduced]
  simp

variable {Γ} in
/-- Every acyclic reversal-closed dart set `F ⊆ Γ.E` is `ψ`-balanced for every gain assignment
`ψ`. -/
theorem IsGainAssignment.isBalancedOn_of_isAcyclic_restrict {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) {F : Set Γ.E} (hF : ∀ e ∈ F, Γ.rev e ∈ F)
    (hac : (Γ.restrict F hF).IsAcyclic) :
    Γ.IsBalancedOn ψ F := by
  rw [hψ.isBalancedOn_iff_reduced]
  intro u c hred hcF
  rw [(Γ.isAcyclic_restrict_iff F hF).mp hac u c hred hcF, pathGain_nil]

variable {Γ} in
/-- An acyclic Serre graph is globally balanced for every gain assignment. -/
theorem IsGainAssignment.isBalanced_of_isAcyclic {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (hac : Γ.IsAcyclic) :
    Γ.IsBalanced ψ := by
  rw [hψ.isBalanced_iff_reduced]
  intro u c hred
  rw [(Γ.isAcyclic_iff).mp hac u c hred, pathGain_nil]

variable {Γ} in
/-- Every spanning tree `T` of `Γ` has a `ψ`-balanced dart set for every gain assignment `ψ`. -/
theorem IsGainAssignment.isBalancedOn_spanningTree {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) :
    Γ.IsBalancedOn ψ T.darts :=
  hψ.isBalancedOn_of_isAcyclic_restrict T.rev_mem T.isTree.isAcyclic

/-! ### Potential characterization of global balance and spanning-tree normalization -/

variable {Γ} in
/-- If `ψ` is globally balanced, then any two paths with the same endpoints have equal gain. -/
theorem IsGainAssignment.pathGain_eq_of_isBalanced {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (hbal : Γ.IsBalanced ψ) {u v : Γ.V} (p q : Γ.Path u v) :
    Γ.pathGain ψ p = Γ.pathGain ψ q := by
  have hclosed : Γ.pathGain ψ (p.comp q.reverse) = 1 :=
    (Γ.isBalanced_iff_forall_closed_path ψ).mp hbal u (p.comp q.reverse)
  rw [pathGain_comp, hψ.pathGain_reverse] at hclosed
  exact mul_inv_eq_one.mp hclosed

/-- If path gains depend only on endpoints, then `ψ` is switching equivalent to the trivial gain
assignment `1` (without connectedness or nonemptiness assumptions on `Γ`). -/
theorem isSwitchingEquiv_one_of_pathGain_eq {ψ : Γ.E → G}
    (h : ∀ (u v : Γ.V) (p q : Γ.Path u v), Γ.pathGain ψ p = Γ.pathGain ψ q) :
    Γ.IsSwitchingEquiv ψ 1 := by
  classical
  let scc : Γ.V → Quiver.StronglyConnectedComponent Γ.V :=
    Quiver.StronglyConnectedComponent.mk
  let rep : Quiver.StronglyConnectedComponent Γ.V → Γ.V := Quotient.out
  have hreach : ∀ v : Γ.V, Nonempty (Γ.Path (rep (scc v)) v) := fun v ↦
    ((Quiver.StronglyConnectedComponent.mk_eq_mk).mp (Quotient.out_eq (scc v))).1
  let chosen : ∀ v : Γ.V, Γ.Path (rep (scc v)) v := fun v ↦ (hreach v).some
  let η : Γ.V → G := fun v ↦ (Γ.pathGain ψ (chosen v))⁻¹
  refine ⟨η, ?_⟩
  ext e
  have he_scc : scc (Γ.src e) = scc (Γ.tgt e) :=
    (Quiver.StronglyConnectedComponent.mk_eq_mk).mpr
      ⟨⟨(Γ.dart e).toPath⟩, ⟨(Quiver.reverse (Γ.dart e)).toPath⟩⟩
  have hrep : rep (scc (Γ.src e)) = rep (scc (Γ.tgt e)) := congrArg rep he_scc
  have hstep := h (rep (scc (Γ.src e))) (Γ.tgt e) ((chosen (Γ.src e)).cons (Γ.dart e))
    ((chosen (Γ.tgt e)).cast hrep.symm rfl)
  rw [pathGain_cons, dart_val, pathGain_cast] at hstep
  simp only [Pi.one_apply, switchGain_apply, η, inv_inv, ← hstep]
  group

/-- Explicit potential-ratio form of switching equivalence to the trivial gain `1`. -/
theorem isSwitchingEquiv_one_iff_exists_potential (ψ : Γ.E → G) :
    Γ.IsSwitchingEquiv ψ 1 ↔
      ∃ η : Γ.V → G, ∀ e : Γ.E, ψ e = η (Γ.src e) * (η (Γ.tgt e))⁻¹ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨η, hη⟩
    refine ⟨η, fun e ↦ ?_⟩
    have he : (1 : G) = (η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e) := congrFun hη e
    calc
      ψ e = η (Γ.src e) * ((η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e)) * (η (Γ.tgt e))⁻¹ := by group
      _ = η (Γ.src e) * 1 * (η (Γ.tgt e))⁻¹ := by rw [← he]
      _ = η (Γ.src e) * (η (Γ.tgt e))⁻¹ := by group
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_⟩
    ext e; simp only [Pi.one_apply, switchGain_apply, hη e]; group

variable {Γ} in
/-- Three-way characterization of global balance for a `G`-gain assignment `ψ` on an arbitrary
Serre graph `Γ`:
1. `Γ.IsBalanced ψ` (every closed path has gain `1`);
2. path gains depend only on endpoints (`∀ u v p q, Γ.pathGain ψ p = Γ.pathGain ψ q`);
3. `ψ` is switching equivalent to `1` (`Γ.IsSwitchingEquiv ψ 1`). -/
theorem IsGainAssignment.isBalanced_tfae {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    List.TFAE
      [Γ.IsBalanced ψ,
        ∀ (u v : Γ.V) (p q : Γ.Path u v), Γ.pathGain ψ p = Γ.pathGain ψ q,
        Γ.IsSwitchingEquiv ψ 1] := by
  tfae_have 1 → 2 := fun h u v p q ↦ hψ.pathGain_eq_of_isBalanced h (u := u) (v := v) p q
  tfae_have 2 → 3 := Γ.isSwitchingEquiv_one_of_pathGain_eq
  tfae_have 3 → 1 := fun h ↦ h.isBalanced_iff.mpr Γ.isBalanced_one
  tfae_finish

variable {Γ} in
/-- Global balance is equivalent to path gains depending only on endpoints. -/
theorem IsGainAssignment.isBalanced_iff_pathGain_eq {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) :
    Γ.IsBalanced ψ ↔
      ∀ (u v : Γ.V) (p q : Γ.Path u v), Γ.pathGain ψ p = Γ.pathGain ψ q :=
  ⟨fun h u v p q ↦ hψ.pathGain_eq_of_isBalanced h (u := u) (v := v) p q,
    fun h ↦ (Γ.isSwitchingEquiv_one_of_pathGain_eq h).isBalanced_iff.mpr Γ.isBalanced_one⟩

variable {Γ} in
/-- Global balance is equivalent to switching equivalence to the trivial gain `1`. -/
theorem IsGainAssignment.isBalanced_iff_isSwitchingEquiv_one {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) :
    Γ.IsBalanced ψ ↔ Γ.IsSwitchingEquiv ψ 1 :=
  ⟨fun h ↦ Γ.isSwitchingEquiv_one_of_pathGain_eq (hψ.isBalanced_iff_pathGain_eq.mp h),
    fun h ↦ h.isBalanced_iff.mpr Γ.isBalanced_one⟩

variable {Γ} in
/-- Global balance is equivalent to the existence of a vertex potential factoring `ψ`. -/
theorem IsGainAssignment.isBalanced_iff_exists_potential {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) :
    Γ.IsBalanced ψ ↔
      ∃ η : Γ.V → G, ∀ e : Γ.E, ψ e = η (Γ.src e) * (η (Γ.tgt e))⁻¹ :=
  hψ.isBalanced_iff_isSwitchingEquiv_one.trans (Γ.isSwitchingEquiv_one_iff_exists_potential ψ)

/-- Vertex potential associated to a spanning tree `T` and base vertex `v₀`, sending `v` to
`(Γ.pathGain ψ (T.path v₀ v))⁻¹`. -/
noncomputable def treePotential (T : Γ.SpanningTree) (ψ : Γ.E → G) (v₀ : Γ.V) : Γ.V → G :=
  fun v ↦ (Γ.pathGain ψ (T.path v₀ v))⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.treePotential`. -/
theorem treePotential_def (T : Γ.SpanningTree) (ψ : Γ.E → G) (v₀ : Γ.V) :
    Γ.treePotential T ψ v₀ = fun v ↦ (Γ.pathGain ψ (T.path v₀ v))⁻¹ := rfl

/-- Evaluation of `TauCeti.SerreGraph.treePotential` at a vertex `v : Γ.V`. -/
@[simp, grind =]
theorem treePotential_apply (T : Γ.SpanningTree) (ψ : Γ.E → G) (v₀ v : Γ.V) :
    Γ.treePotential T ψ v₀ v = (Γ.pathGain ψ (T.path v₀ v))⁻¹ := rfl

/-- The spanning-tree potential at the base vertex `v₀` equals `1`. -/
theorem treePotential_self (T : Γ.SpanningTree) (ψ : Γ.E → G) (v₀ : Γ.V) :
    Γ.treePotential T ψ v₀ v₀ = 1 := by simp

variable {Γ} in
/-- Switching `ψ` by the spanning-tree potential `Γ.treePotential T ψ v₀` sends every dart `e` to
the path gain of its fundamental based tree loop
`((T.path v₀ (Γ.src e)).cons (Γ.dart e)).comp (T.path (Γ.tgt e) v₀)`. -/
theorem IsGainAssignment.switchGain_treePotential_eq_pathGain {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E) :
    Γ.switchGain ψ (Γ.treePotential T ψ v₀) e =
      Γ.pathGain ψ (((T.path v₀ (Γ.src e)).cons (Γ.dart e)).comp (T.path (Γ.tgt e) v₀)) := by
  rw [switchGain_apply, treePotential_apply, treePotential_apply, inv_inv,
    ← hψ.pathGain_reverse (T.path v₀ (Γ.tgt e)), T.reverse_path, pathGain_comp, pathGain_cons,
    dart_val]

variable {Γ} in
/-- Switching `ψ` by the spanning-tree potential `Γ.treePotential T ψ v₀` evaluates at every dart
`e` to the fundamental-group monodromy `hψ.pathGroupHom v₀ (T.loop v₀ e)`. -/
theorem IsGainAssignment.switchGain_treePotential_eq_pathGroupHom_loop {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E) :
    Γ.switchGain ψ (Γ.treePotential T ψ v₀) e = hψ.pathGroupHom v₀ (T.loop v₀ e) := by
  rw [T.loop_def, hψ.pathGroupHom_ofPath, hψ.switchGain_treePotential_eq_pathGain]

variable {Γ} in
/-- Switching `ψ` by `Γ.treePotential T ψ v₀` normalizes every tree dart `e ∈ T.darts` to `1`. -/
theorem IsGainAssignment.switchGain_treePotential_eq_one_of_mem {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E} (he : e ∈ T.darts) :
    Γ.switchGain ψ (Γ.treePotential T ψ v₀) e = 1 := by
  rw [hψ.switchGain_treePotential_eq_pathGroupHom_loop T v₀ e, T.loop_eq_one v₀ he, map_one]

variable {Γ} in
private theorem pathGain_switchGain_treePotential_of_subset_tree {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) (v₀ : Γ.V) {a b : Γ.V} (p : Γ.Path a b)
    (hp : ∀ d ∈ Path.darts Γ p, d ∈ T.darts) :
    Γ.pathGain (Γ.switchGain ψ (Γ.treePotential T ψ v₀)) p = 1 := by
  induction p with
  | nil => simp
  | cons p f ih =>
    rw [pathGain_cons, ih fun d hd ↦ hp d (by simp [hd]),
      hψ.switchGain_treePotential_eq_one_of_mem T v₀ (hp f.val (by simp)), mul_one]

variable {Γ} in
/-- Co-tree criterion for global balance: given a spanning tree `T` and base vertex `v₀`, a gain
assignment `ψ` is globally balanced if and only if its tree-switched gain equals `1` on every
co-tree dart `e ∉ T.darts`. -/
theorem IsGainAssignment.isBalanced_iff_forall_notMem_spanningTree {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Γ.IsBalanced ψ ↔ ∀ e ∉ T.darts, Γ.switchGain ψ (Γ.treePotential T ψ v₀) e = 1 := by
  rw [← Γ.isBalanced_switchGain_iff ψ (Γ.treePotential T ψ v₀),
    (hψ.switchGain (Γ.treePotential T ψ v₀)).isBalanced_iff_isSwitchingEquiv_one]
  refine ⟨fun h e ↦ ?_, fun h ↦ ⟨1, ?_⟩⟩
  · intro he
    have hbal : Γ.IsBalanced (Γ.switchGain ψ (Γ.treePotential T ψ v₀)) :=
      h.isBalanced_iff.mpr Γ.isBalanced_one
    have hloop := (Γ.isBalanced_iff_forall_closed_path
      (Γ.switchGain ψ (Γ.treePotential T ψ v₀))).mp hbal v₀
      (((T.path v₀ (Γ.src e)).cons (Γ.dart e)).comp (T.path (Γ.tgt e) v₀))
    rw [pathGain_comp, pathGain_cons, dart_val] at hloop
    have hp₁ := pathGain_switchGain_treePotential_of_subset_tree hψ T v₀ (T.path v₀ (Γ.src e))
      fun d hd ↦ T.mem_of_mem_darts_path hd
    have hp₂ := pathGain_switchGain_treePotential_of_subset_tree hψ T v₀ (T.path (Γ.tgt e) v₀)
      fun d hd ↦ T.mem_of_mem_darts_path hd
    by_cases hmem : e ∈ T.darts
    · exact False.elim (he hmem)
    · simpa [hp₁, hp₂] using hloop
  · ext e
    rw [Pi.one_apply, switchGain_one]
    by_cases he : e ∈ T.darts
    · exact (hψ.switchGain_treePotential_eq_one_of_mem T v₀ he).symm
    · exact (h e he).symm

end Balanced

end TauCeti.SerreGraph
