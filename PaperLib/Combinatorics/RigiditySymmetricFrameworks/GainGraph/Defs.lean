module

public import TauCeti.Combinatorics.Graph.Serre.Aut
public import TauCeti.Combinatorics.Graph.Serre.Iso

/-!
# Gain Graphs: Graph Isomorphisms, Path Gains, Switching, and Balance Definitions

Core definitions and basic API for `G`-gain graphs on Serre graphs (`TauCeti.SerreGraph`),
without finiteness or connectedness assumptions:

1. **Bundled Serre-graph isomorphism bridges (`section Iso`)**: re-exports `SerreGraph.Iso` and
   provides `toHom_def`, `symm_comp_toHom`, `toHom_comp_symm`, `toAut`, and `Aut.toIso`.
2. **Multiplicative path gains and balance (`section MonoidDefs`)**: `pathGain` (built on
   `Quiver.Path.weight`), `IsBalancedOn`, and `IsBalanced`, together with functoriality,
   monotonicity, and trivial-labelling lemmas.
3. **Gain assignments and vertex-potential switching (`section GroupDefs`)**: `IsGainAssignment`,
   `switchGain`, preservation of gain assignments under switching (`IsGainAssignment.switchGain`),
   `IsSwitchingEquiv`, and equivalence-relation laws (`isSwitchingEquiv_equivalence`).

## Main declarations

* `TauCeti.SerreGraph.Iso.toAut`: view a self-isomorphism of `Γ` as an automorphism.
* `TauCeti.SerreGraph.Aut.toIso`: view an automorphism of `Γ` as a self-isomorphism.
* `TauCeti.SerreGraph.pathGain`, `TauCeti.SerreGraph.IsBalancedOn`,
  `TauCeti.SerreGraph.IsBalanced`.
* `TauCeti.SerreGraph.IsGainAssignment`, `TauCeti.SerreGraph.switchGain`,
  `TauCeti.SerreGraph.IsGainAssignment.switchGain`, `TauCeti.SerreGraph.IsSwitchingEquiv`,
  `TauCeti.SerreGraph.isSwitchingEquiv_equivalence`.

## References

* Jack Esson, Eleftherios Kastis, Bernd Schulze, *Orientation-Reversing Crystallographic
  Rigidity*, arXiv:2502.14392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w x y

namespace TauCeti.SerreGraph

/-! ### Bundled isomorphisms of Serre graphs -/

section Iso

namespace Iso

variable {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{w, x}}

/-- Definitional unfolding of `TauCeti.SerreGraph.Iso.toHom`. -/
theorem toHom_def (φ : Γ.Iso Δ) :
    φ.toHom = ⟨φ.equivV, φ.equivE, φ.map_src, φ.map_rev⟩ := rfl

/-- Composing `φ.symm.toHom` with `φ.toHom` yields the identity morphism on `Γ`. -/
theorem symm_comp_toHom (φ : Γ.Iso Δ) : Hom.comp φ.symm.toHom φ.toHom = Hom.id Γ :=
  φ.symm_toHom_comp_toHom

/-- Composing `φ.toHom` with `φ.symm.toHom` yields the identity morphism on `Δ`. -/
theorem toHom_comp_symm (φ : Γ.Iso Δ) : Hom.comp φ.toHom φ.symm.toHom = Hom.id Δ :=
  φ.toHom_comp_symm_toHom

/-- Self-isomorphisms of a Serre graph correspond to its automorphisms. -/
def toAut (φ : Γ.Iso Γ) : Γ.Aut :=
  ⟨φ.equivV, φ.equivE, φ.map_src, φ.map_rev⟩

/-- The vertex equivalence of `φ.toAut` agrees with `φ.equivV`. -/
@[simp, grind =]
theorem toAut_equivV (φ : Γ.Iso Γ) : φ.toAut.equivV = φ.equivV := rfl

/-- The dart equivalence of `φ.toAut` agrees with `φ.equivE`. -/
@[simp, grind =]
theorem toAut_equivE (φ : Γ.Iso Γ) : φ.toAut.equivE = φ.equivE := rfl

end Iso

/-- View an automorphism of `Γ` as a self-isomorphism. -/
def Aut.toIso {Γ : SerreGraph.{u, v}} (φ : Γ.Aut) : Γ.Iso Γ :=
  ⟨φ.equivV, φ.equivE, φ.map_src, φ.map_rev⟩

/-- The vertex equivalence of `φ.toIso` agrees with `φ.equivV`. -/
@[simp, grind =]
theorem Aut.toIso_equivV {Γ : SerreGraph.{u, v}} (φ : Γ.Aut) : φ.toIso.equivV = φ.equivV := rfl

/-- The dart equivalence of `φ.toIso` agrees with `φ.equivE`. -/
@[simp, grind =]
theorem Aut.toIso_equivE {Γ : SerreGraph.{u, v}} (φ : Γ.Aut) : φ.toIso.equivE = φ.equivE := rfl

end Iso

/-! ### Gain assignments, path gains, vertex-potential switching, and balanced sets -/

section MonoidDefs

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Monoid G]

/-- Ordered multiplicative gain `ψ(e₁) ⋯ ψ(eₘ)` of a directed path `p` in `Γ` under a dart
labelling `ψ : Γ.E → G`, with the empty path having gain `1`. -/
def pathGain (ψ : Γ.E → G) {a b : Γ.V} (p : Γ.Path a b) : G :=
  p.weight fun {i j : Γ.V} (e : i ⟶ j) ↦ ψ e.val

/-- Definitional unfolding of `TauCeti.SerreGraph.pathGain`. -/
theorem pathGain_def (ψ : Γ.E → G) {a b : Γ.V} (p : Γ.Path a b) :
    Γ.pathGain ψ p = p.weight fun {i j : Γ.V} (e : i ⟶ j) ↦ ψ e.val := rfl

/-- The empty path has path gain `1`. -/
@[simp, grind =]
theorem pathGain_nil (ψ : Γ.E → G) (a : Γ.V) :
    Γ.pathGain ψ (Quiver.Path.nil : Γ.Path a a) = 1 :=
  Quiver.Path.weight_nil (fun {i j : Γ.V} (f : i ⟶ j) ↦ ψ f.val) a

/-- Appending a dart `e` to a path `p` multiplies its path gain on the right by `ψ e.1`. -/
@[simp, grind =]
theorem pathGain_cons (ψ : Γ.E → G) {a b c : Γ.V} (p : Γ.Path a b) (e : b ⟶ c) :
    Γ.pathGain ψ (p.cons e) = Γ.pathGain ψ p * ψ e.val :=
  Quiver.Path.weight_cons (fun {i j : Γ.V} (f : i ⟶ j) ↦ ψ f.val) p e

/-- The path gain of a single-dart path `e.toPath` is `ψ e.1`. -/
@[simp, grind =]
theorem pathGain_toPath (ψ : Γ.E → G) {a b : Γ.V} (e : a ⟶ b) :
    Γ.pathGain ψ e.toPath = ψ e.val := by
  change Γ.pathGain ψ (Quiver.Path.nil.cons e) = ψ e.val
  rw [pathGain_cons, pathGain_nil, one_mul]

/-- Path gain is multiplicative with respect to path concatenation `p.comp q`. -/
@[simp, grind =]
theorem pathGain_comp (ψ : Γ.E → G) {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    Γ.pathGain ψ (p.comp q) = Γ.pathGain ψ p * Γ.pathGain ψ q :=
  Quiver.Path.weight_comp (fun {i j : Γ.V} (f : i ⟶ j) ↦ ψ f.val) p q

/-- Casting endpoints of a path preserves its path gain. -/
@[simp, grind =]
theorem pathGain_cast (ψ : Γ.E → G) {a b a' b' : Γ.V} (ha : a = a') (hb : b = b')
    (p : Γ.Path a b) :
    Γ.pathGain ψ (p.cast ha hb) = Γ.pathGain ψ p := by
  subst ha hb; rfl

/-- Every path has gain `1` under the trivial dart labelling `1`. -/
@[simp, grind =]
theorem pathGain_one {a b : Γ.V} (p : Γ.Path a b) :
    Γ.pathGain (1 : Γ.E → G) p = 1 := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- Every path has gain `1` under the constant dart labelling `fun _ ↦ 1`. -/
@[simp, grind =]
theorem pathGain_const_one {a b : Γ.V} (p : Γ.Path a b) :
    Γ.pathGain (fun _ ↦ (1 : G)) p = 1 :=
  Γ.pathGain_one p

/-- Compatibility of `pathGain` with a monoid homomorphism on the target monoid. -/
theorem map_pathGain {H : Type*} [Monoid H] (f : G →* H) (ψ : Γ.E → G)
    {a b : Γ.V} (p : Γ.Path a b) :
    f (Γ.pathGain ψ p) = Γ.pathGain (f ∘ ψ) p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- Compatibility of `pathGain` with a Serre-graph morphism. -/
theorem Hom.pathGain_mapPath {Δ : SerreGraph.{x, y}} (f : Γ.Hom Δ) (ψ : Δ.E → G)
    {a b : Γ.V} (p : Γ.Path a b) :
    Δ.pathGain ψ (f.toPrefunctor.mapPath p) = Γ.pathGain (ψ ∘ f.mapE) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, Δ.pathGain_cons, Γ.pathGain_cons, ih,
      Hom.toPrefunctor_map_val, Function.comp_apply]

/-- A subset of darts `S ⊆ Γ.E` is `ψ`-balanced if every closed path in `Γ` all of whose darts
belong to `S` has trivial path gain `1`. -/
def IsBalancedOn (ψ : Γ.E → G) (S : Set Γ.E) : Prop :=
  ∀ (u : Γ.V) (c : Γ.Path u u), (∀ e ∈ Path.darts Γ c, e ∈ S) → Γ.pathGain ψ c = 1

/-- Definitional unfolding of `TauCeti.SerreGraph.IsBalancedOn`. -/
theorem isBalancedOn_def (ψ : Γ.E → G) (S : Set Γ.E) :
    Γ.IsBalancedOn ψ S =
      ∀ (u : Γ.V) (c : Γ.Path u u), (∀ e ∈ Path.darts Γ c, e ∈ S) → Γ.pathGain ψ c = 1 := rfl

/-- Logical characterization of `TauCeti.SerreGraph.IsBalancedOn`. -/
@[simp, grind =]
theorem isBalancedOn_iff (ψ : Γ.E → G) (S : Set Γ.E) :
    Γ.IsBalancedOn ψ S ↔
      ∀ (u : Γ.V) (c : Γ.Path u u), (∀ e ∈ Path.darts Γ c, e ∈ S) → Γ.pathGain ψ c = 1 :=
  Iff.rfl

/-- A dart labelling `ψ : Γ.E → G` is globally balanced if the entire dart set `Set.univ` is
`ψ`-balanced. -/
def IsBalanced (ψ : Γ.E → G) : Prop :=
  Γ.IsBalancedOn ψ Set.univ

/-- Definitional unfolding of `TauCeti.SerreGraph.IsBalanced`. -/
theorem isBalanced_def (ψ : Γ.E → G) : Γ.IsBalanced ψ = Γ.IsBalancedOn ψ Set.univ := rfl

/-- Global balance is equivalent to `IsBalancedOn ψ Set.univ`. -/
theorem isBalanced_iff_isBalancedOn_univ (ψ : Γ.E → G) :
    Γ.IsBalanced ψ ↔ Γ.IsBalancedOn ψ Set.univ := Iff.rfl

/-- Global balance holds if and only if every closed path in `Γ` has path gain `1`. -/
@[simp, grind =]
theorem isBalanced_iff_forall_closed_path (ψ : Γ.E → G) :
    Γ.IsBalanced ψ ↔ ∀ (u : Γ.V) (c : Γ.Path u u), Γ.pathGain ψ c = 1 := by
  simp [isBalanced_iff_isBalancedOn_univ]

/-- The empty dart set is balanced for every dart labelling. -/
theorem isBalancedOn_empty (ψ : Γ.E → G) : Γ.IsBalancedOn ψ ∅ := by
  intro u c hc
  have hnil : Path.darts Γ c = [] := List.eq_nil_iff_forall_not_mem.mpr hc
  have hlen : c.length = 0 := by rw [← Path.length_darts Γ c, hnil, List.length_nil]
  rw [Quiver.Path.eq_nil_of_length_zero c hlen, pathGain_nil]

/-- Every dart set is balanced under the trivial labelling `1`. -/
theorem isBalancedOn_one (S : Set Γ.E) : Γ.IsBalancedOn (1 : Γ.E → G) S := by
  simp

/-- The trivial dart labelling `1` is globally balanced. -/
theorem isBalanced_one : Γ.IsBalanced (1 : Γ.E → G) :=
  Γ.isBalancedOn_one Set.univ

variable {Γ} in
/-- Subset monotonicity of balanced dart sets. -/
theorem IsBalancedOn.mono {ψ : Γ.E → G} {S S' : Set Γ.E}
    (h : Γ.IsBalancedOn ψ S) (hsub : S' ⊆ S) : Γ.IsBalancedOn ψ S' :=
  fun u c hc ↦ h u c fun e he ↦ hsub (hc e he)

variable {Γ} in
/-- Every dart subset is balanced under a globally balanced dart labelling. -/
theorem IsBalanced.isBalancedOn {ψ : Γ.E → G} (h : Γ.IsBalanced ψ) (S : Set Γ.E) :
    Γ.IsBalancedOn ψ S :=
  h.mono (Set.subset_univ S)

end MonoidDefs

section GroupDefs

variable (Γ : SerreGraph.{u, v}) {G : Type w} [Group G]

/-- A map `ψ : Γ.E → G` on the darts of a Serre graph `Γ` is a `G`-gain assignment (or voltage
assignment) if reversing a dart inverts its gain: `ψ (Γ.rev e) = (ψ e)⁻¹` for every `e : Γ.E`. -/
def IsGainAssignment (ψ : Γ.E → G) : Prop :=
  ∀ e : Γ.E, ψ (Γ.rev e) = (ψ e)⁻¹

/-- Definitional unfolding of `TauCeti.SerreGraph.IsGainAssignment`. -/
theorem isGainAssignment_def (ψ : Γ.E → G) :
    Γ.IsGainAssignment ψ = ∀ e : Γ.E, ψ (Γ.rev e) = (ψ e)⁻¹ := rfl

/-- Logical characterization of `TauCeti.SerreGraph.IsGainAssignment`. -/
@[simp, grind =]
theorem isGainAssignment_iff (ψ : Γ.E → G) :
    Γ.IsGainAssignment ψ ↔ ∀ e : Γ.E, ψ (Γ.rev e) = (ψ e)⁻¹ := Iff.rfl

/-- The trivial dart labelling sending every dart to `1` is a gain assignment. -/
theorem isGainAssignment_one : Γ.IsGainAssignment (1 : Γ.E → G) := by simp

/-- The constant dart map `fun _ ↦ 1` is a gain assignment. -/
theorem isGainAssignment_const_one : Γ.IsGainAssignment (fun _ ↦ (1 : G)) :=
  Γ.isGainAssignment_one

variable {Γ} in
/-- Reversing a dart inverts its gain under a gain assignment. -/
theorem IsGainAssignment.apply_rev {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    ψ (Γ.rev e) = (ψ e)⁻¹ :=
  hψ e

variable {Γ} in
/-- A dart gain multiplied on the right by the gain of its reverse equals `1`. -/
theorem IsGainAssignment.mul_apply_rev {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    ψ e * ψ (Γ.rev e) = 1 := by
  rw [hψ e, mul_inv_cancel]

variable {Γ} in
/-- The gain of a reversed dart multiplied on the right by the dart gain equals `1`. -/
theorem IsGainAssignment.apply_rev_mul {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ) (e : Γ.E) :
    ψ (Γ.rev e) * ψ e = 1 := by
  rw [hψ e, inv_mul_cancel]

variable {Γ} in
/-- Pushing a gain assignment forward along a group homomorphism yields a gain assignment. -/
theorem IsGainAssignment.comp_monoidHom {H : Type*} [Group H] {ψ : Γ.E → G}
    (hψ : Γ.IsGainAssignment ψ) (f : G →* H) : Γ.IsGainAssignment (f ∘ ψ) := by
  intro e; simp [Function.comp_apply, hψ e]

variable {Γ} in
/-- Pulling a gain assignment back along a Serre-graph morphism yields a gain assignment. -/
theorem IsGainAssignment.comp_hom {Δ : SerreGraph.{x, y}} {ψ : Δ.E → G}
    (hψ : Δ.IsGainAssignment ψ) (f : Γ.Hom Δ) : Γ.IsGainAssignment (ψ ∘ f.mapE) := by
  intro e; simp [Function.comp_apply, hψ (f.mapE e)]

/-- Vertex-potential switching of a dart map `ψ : Γ.E → G` by a vertex potential `η : Γ.V → G`,
sending `e` to `(η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e)`. -/
def switchGain (ψ : Γ.E → G) (η : Γ.V → G) : Γ.E → G :=
  fun e ↦ (η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e)

/-- Definitional unfolding of `TauCeti.SerreGraph.switchGain`. -/
theorem switchGain_def (ψ : Γ.E → G) (η : Γ.V → G) :
    Γ.switchGain ψ η = fun e ↦ (η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e) := rfl

/-- Evaluation of `TauCeti.SerreGraph.switchGain` at a dart `e : Γ.E`. -/
@[simp, grind =]
theorem switchGain_apply (ψ : Γ.E → G) (η : Γ.V → G) (e : Γ.E) :
    Γ.switchGain ψ η e = (η (Γ.src e))⁻¹ * ψ e * η (Γ.tgt e) := rfl

/-- Switching by the trivial potential `1` leaves `ψ` unchanged. -/
@[simp, grind =]
theorem switchGain_one (ψ : Γ.E → G) : Γ.switchGain ψ 1 = ψ := by ext e; simp

/-- Switching by the constant potential `fun _ ↦ 1` leaves `ψ` unchanged. -/
@[simp, grind =]
theorem switchGain_const_one (ψ : Γ.E → G) : Γ.switchGain ψ (fun _ ↦ (1 : G)) = ψ :=
  Γ.switchGain_one ψ

/-- Iterated potential switching obeys the right-action law `(ψ ^ η₁) ^ η₂ = ψ ^ (η₁ * η₂)`. -/
@[simp, grind =]
theorem switchGain_switchGain (ψ : Γ.E → G) (η₁ η₂ : Γ.V → G) :
    Γ.switchGain (Γ.switchGain ψ η₁) η₂ = Γ.switchGain ψ (η₁ * η₂) := by
  ext e; simp [mul_inv_rev, mul_assoc]

variable {Γ} in
/-- Switching a gain assignment by any vertex potential preserves the gain-assignment law
`ψ^η (Γ.rev e) = (ψ^η e)⁻¹`. -/
theorem IsGainAssignment.switchGain {ψ : Γ.E → G} (hψ : Γ.IsGainAssignment ψ)
    (η : Γ.V → G) : Γ.IsGainAssignment (Γ.switchGain ψ η) := by
  intro e; simp [hψ e, mul_inv_rev, mul_assoc]

/-- Two dart labellings `ψ₁, ψ₂ : Γ.E → G` are switching equivalent if `ψ₂ = Γ.switchGain ψ₁ η`
for some vertex potential `η : Γ.V → G`. -/
def IsSwitchingEquiv (ψ₁ ψ₂ : Γ.E → G) : Prop :=
  ∃ η : Γ.V → G, ψ₂ = Γ.switchGain ψ₁ η

/-- Definitional unfolding of `TauCeti.SerreGraph.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_def (ψ₁ ψ₂ : Γ.E → G) :
    Γ.IsSwitchingEquiv ψ₁ ψ₂ = ∃ η : Γ.V → G, ψ₂ = Γ.switchGain ψ₁ η := rfl

/-- Logical characterization of `TauCeti.SerreGraph.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_iff (ψ₁ ψ₂ : Γ.E → G) :
    Γ.IsSwitchingEquiv ψ₁ ψ₂ ↔ ∃ η : Γ.V → G, ψ₂ = Γ.switchGain ψ₁ η := Iff.rfl

/-- Reflexivity of potential switching equivalence. -/
@[refl]
theorem IsSwitchingEquiv.refl (ψ : Γ.E → G) : Γ.IsSwitchingEquiv ψ ψ :=
  ⟨1, (Γ.switchGain_one ψ).symm⟩

/-- Every dart map `ψ` is switching equivalent to `Γ.switchGain ψ η`. -/
theorem isSwitchingEquiv_switchGain (ψ : Γ.E → G) (η : Γ.V → G) :
    Γ.IsSwitchingEquiv ψ (Γ.switchGain ψ η) :=
  ⟨η, rfl⟩

variable {Γ} in
/-- Symmetry of potential switching equivalence. -/
@[symm]
theorem IsSwitchingEquiv.symm {ψ₁ ψ₂ : Γ.E → G} (h : Γ.IsSwitchingEquiv ψ₁ ψ₂) :
    Γ.IsSwitchingEquiv ψ₂ ψ₁ := by
  rcases h with ⟨η, rfl⟩
  exact ⟨η⁻¹, by rw [Γ.switchGain_switchGain, mul_inv_cancel, Γ.switchGain_one]⟩

variable {Γ} in
/-- Transitivity of potential switching equivalence. -/
@[trans]
theorem IsSwitchingEquiv.trans {ψ₁ ψ₂ ψ₃ : Γ.E → G}
    (h₁₂ : Γ.IsSwitchingEquiv ψ₁ ψ₂) (h₂₃ : Γ.IsSwitchingEquiv ψ₂ ψ₃) :
    Γ.IsSwitchingEquiv ψ₁ ψ₃ := by
  rcases h₁₂ with ⟨η₁, rfl⟩
  rcases h₂₃ with ⟨η₂, rfl⟩
  exact ⟨η₁ * η₂, Γ.switchGain_switchGain ψ₁ η₁ η₂⟩

/-- Vertex-potential switching equivalence is an equivalence relation on `Γ.E → G`. -/
theorem isSwitchingEquiv_equivalence :
    Equivalence (Γ.IsSwitchingEquiv (G := G)) :=
  ⟨IsSwitchingEquiv.refl Γ, IsSwitchingEquiv.symm, IsSwitchingEquiv.trans⟩

end GroupDefs

end TauCeti.SerreGraph
