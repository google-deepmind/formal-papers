/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.NetworkTorsor.Defs
import Mathlib.Tactic.Group

/-!
# Edge Potentials, Gauge Equivalence, and Potential Torsors on Graphs

Antisymmetric $G$-valued edge potentials (or $G$-connections) on simple graphs, gauge
transformations and gauge equivalence, group synchronization solutions and consistency, the
canonical orientation-independent network $G$-torsor $\mathcal{P}^\psi$ and oriented network
$G$-torsors $\mathcal{P}^{\psi, o}$ associated to an edge potential $\psi$, canonical
isomorphisms between them, and classification up to gauge equivalence.

## Main definitions

* **Edge potentials (`PaperLib.SimpleGraph.EdgePotential`)**:
  `PaperLib.SimpleGraph.EdgePotential`, `PaperLib.SimpleGraph.EdgePotential.ofAdj`,
  `PaperLib.SimpleGraph.EdgePotential.coboundary`,
  `PaperLib.SimpleGraph.EdgePotential.gaugeTransform`,
  `PaperLib.SimpleGraph.EdgePotential.IsGaugeEquiv`,
  `PaperLib.SimpleGraph.EdgePotential.IsSyncSolution`,
  `PaperLib.SimpleGraph.EdgePotential.syncSolutionGaugeEquiv`,
  `PaperLib.SimpleGraph.EdgePotential.IsConsistent`.
* **Canonical and oriented network $G$-torsors**:
  `PaperLib.SimpleGraph.dartOfMem`, `PaperLib.SimpleGraph.EdgePotential.edgeSetoid`,
  `PaperLib.SimpleGraph.EdgePotential.dartDiff`,
  `PaperLib.SimpleGraph.EdgePotential.networkTorsor`,
  `PaperLib.SimpleGraph.EdgePotential.networkTorsorSectionEquivSync`,
  `PaperLib.SimpleGraph.EdgePotential.gaugeEquivNetworkTorsorIso`,
  `PaperLib.SimpleGraph.DartOrientation`,
  `PaperLib.SimpleGraph.EdgePotential.orientedNetworkTorsor`,
  `PaperLib.SimpleGraph.EdgePotential.orientedNetworkTorsorIso`,
  `PaperLib.SimpleGraph.EdgePotential.orientedGaugeEquivNetworkTorsorIso`,
  `PaperLib.SimpleGraph.EdgePotential.orientedNetworkTorsorSectionEquivSync`.

## Main results

* **Edge potential and gauge equivalence API**:
  `PaperLib.SimpleGraph.EdgePotential.ext`, `PaperLib.SimpleGraph.EdgePotential.symm_eq_inv`,
  `PaperLib.SimpleGraph.EdgePotential.one_apply`,
  `PaperLib.SimpleGraph.EdgePotential.gaugeTransform_apply`,
  `PaperLib.SimpleGraph.EdgePotential.gaugeTransform_one`,
  `PaperLib.SimpleGraph.EdgePotential.gaugeTransform_mul`,
  `PaperLib.SimpleGraph.EdgePotential.isGaugeEquiv_equivalence`.
* **Group synchronization and consistency**:
  `PaperLib.SimpleGraph.EdgePotential.isSyncSolution_iff_adj`,
  `PaperLib.SimpleGraph.EdgePotential.isSyncSolution_gaugeTransform_iff`,
  `PaperLib.SimpleGraph.EdgePotential.isConsistent_iff_isGaugeEquiv_one`,
  `PaperLib.SimpleGraph.EdgePotential.isConsistent_gaugeTransform_iff`.
* **Torsor sections, orientation independence, and gauge classification**:
  `PaperLib.SimpleGraph.EdgePotential.networkTorsor_vertexStalk`,
  `PaperLib.SimpleGraph.EdgePotential.networkTorsor_res_eq_of_adj`,
  `PaperLib.SimpleGraph.EdgePotential.nonempty_section_networkTorsor_iff`,
  `PaperLib.SimpleGraph.EdgePotential.nonempty_iso_iff_isGaugeEquiv`,
  `PaperLib.SimpleGraph.EdgePotential.orientedNetworkTorsor_res_fst`,
  `PaperLib.SimpleGraph.EdgePotential.orientedNetworkTorsor_res_snd`.

## References

* J. L. Gross, *Voltage graphs*, Discrete Mathematics **9** (1974), no. 3, 239–246,
  doi:10.1016/0012-365x(74)90006-5.
* T. Zaslavsky, *Signed graphs*, Discrete Applied Mathematics **4** (1982), no. 1, 47–74,
  doi:10.1016/0166-218x(82)90033-6.
* A. Singer, *Angular synchronization by eigenvectors and semidefinite programming*, Applied and
  Computational Harmonic Analysis **30** (2010), no. 1, 20–36,
  doi:10.1016/j.acha.2010.02.001.
* T. Sunada, *Topological Crystallography*, Springer, Tokyo, 2012,
  doi:10.1007/978-4-431-54177-6.
* R. Diestel, *Graph Theory*, Springer, Berlin, 2017,
  doi:10.1007/978-3-662-53622-3.
* Daiyuan Li, Shreya Arya, Robert Ghrist, *Learning from Frustration: Torsor CNNs on Graphs*,
  arXiv:2510.23288 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u x

namespace SimpleGraph

open _root_.SimpleGraph

open scoped RightActions Sym2 PaperLib.MulOpposite

/-! ### Edge Potentials on Simple Graphs -/

/-- An antisymmetric `G`-valued edge potential (or `G`-connection) on a simple graph `X`
assigns a group element `ψ d : G` to each dart `d : X.Dart` such that reversing the dart
inverts the value: `ψ d.symm = (ψ d)⁻¹`. -/
structure EdgePotential {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G] where
  /-- The value of the edge potential on each dart `d : X.Dart`. -/
  toFun : X.Dart → G
  /-- Antisymmetry under dart reversal. -/
  symm_eq_inv' : ∀ d : X.Dart, toFun d.symm = (toFun d)⁻¹

namespace EdgePotential

section Basic

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]

instance instDFunLike : DFunLike (EdgePotential X G) X.Dart (fun _ ↦ G) where
  coe ψ := ψ.toFun
  coe_injective := by
    intro ψ₁ ψ₂ h
    cases ψ₁
    cases ψ₂
    congr

@[simp]
theorem toFun_eq_coe (ψ : EdgePotential X G) : ψ.toFun = ψ :=
  rfl

@[simp]
theorem coe_mk (f : X.Dart → G) (h : ∀ d : X.Dart, f d.symm = (f d)⁻¹) :
    (EdgePotential.mk f h : X.Dart → G) = f :=
  rfl

@[ext]
theorem ext {ψ₁ ψ₂ : EdgePotential X G} (h : ∀ d : X.Dart, ψ₁ d = ψ₂ d) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

/-- Reversing a dart inverts the value of an edge potential. -/
@[simp, grind =]
theorem symm_eq_inv (ψ : EdgePotential X G) (d : X.Dart) : ψ d.symm = (ψ d)⁻¹ :=
  ψ.symm_eq_inv' d

theorem mul_symm_self (ψ : EdgePotential X G) (d : X.Dart) : ψ d * ψ d.symm = 1 := by
  simp

theorem symm_mul_self (ψ : EdgePotential X G) (d : X.Dart) : ψ d.symm * ψ d = 1 := by
  simp

/-- Construct an edge potential on `X` from an antisymmetric function on ordered adjacent
vertex pairs. -/
@[expose] def ofAdj (f : ∀ {u v : V}, X.Adj u v → G)
    (hf : ∀ {u v : V} (h : X.Adj u v), f h.symm = (f h)⁻¹) :
    EdgePotential X G where
  toFun d := f d.adj
  symm_eq_inv' d := hf d.adj

@[simp]
theorem ofAdj_apply (f : ∀ {u v : V}, X.Adj u v → G)
    (hf : ∀ {u v : V} (h : X.Adj u v), f h.symm = (f h)⁻¹) (d : X.Dart) :
    ofAdj f hf d = f d.adj :=
  rfl

instance instOne : One (EdgePotential X G) where
  one :=
    { toFun := fun _ ↦ 1
      symm_eq_inv' := fun _ ↦ inv_one.symm }

/-- The trivial edge potential takes the value `1` on every dart. -/
@[simp, grind =]
theorem one_apply (d : X.Dart) : (1 : EdgePotential X G) d = 1 :=
  rfl

/-- The coboundary edge potential associated to a vertex assignment `g : V → G`, sending a
dart `d` to `g d.fst * (g d.snd)⁻¹`. -/
@[expose] def coboundary (X : _root_.SimpleGraph V) (g : V → G) : EdgePotential X G where
  toFun d := g d.fst * (g d.snd)⁻¹
  symm_eq_inv' d := by
    simp [mul_inv_rev]

@[simp]
theorem coboundary_apply (g : V → G) (d : X.Dart) :
    coboundary X g d = g d.fst * (g d.snd)⁻¹ :=
  rfl

end Basic

/-! ### Gauge Transformations and Gauge Equivalence -/

section Gauge

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]

/-- Gauge transformation of an edge potential `ψ` by a vertex assignment `γ : V → G`,
sending a dart `d` to `(γ d.fst)⁻¹ * ψ d * γ d.snd`. -/
@[expose] def gaugeTransform (γ : V → G) (ψ : EdgePotential X G) : EdgePotential X G where
  toFun d := (γ d.fst)⁻¹ * ψ d * γ d.snd
  symm_eq_inv' d := by
    simp [mul_inv_rev, mul_assoc]

/-- Pointwise evaluation of a gauge-transformed edge potential on a dart. -/
@[simp, grind =]
theorem gaugeTransform_apply (ψ : EdgePotential X G) (γ : V → G) (d : X.Dart) :
    (ψ.gaugeTransform γ) d = (γ d.fst)⁻¹ * ψ d * γ d.snd :=
  rfl

/-- Gauge transforming by the constant identity assignment `1` leaves an edge potential
unchanged. -/
@[simp]
theorem gaugeTransform_one (ψ : EdgePotential X G) : ψ.gaugeTransform 1 = ψ := by
  ext d
  simp

/-- Composition law for successive gauge transformations. -/
theorem gaugeTransform_mul (ψ : EdgePotential X G) (γ₁ γ₂ : V → G) :
    (ψ.gaugeTransform γ₁).gaugeTransform γ₂ = ψ.gaugeTransform (γ₁ * γ₂) := by
  ext d
  simp [mul_inv_rev, mul_assoc]

/-- Two edge potentials `ψ₁` and `ψ₂` on `X` are gauge-equivalent if there exists a vertex
assignment `γ : V → G` such that `ψ₂ = ψ₁.gaugeTransform γ`. -/
@[expose] def IsGaugeEquiv (ψ₁ ψ₂ : EdgePotential X G) : Prop :=
  ∃ γ : V → G, ψ₂ = ψ₁.gaugeTransform γ

theorem isGaugeEquiv_def (ψ₁ ψ₂ : EdgePotential X G) :
    ψ₁.IsGaugeEquiv ψ₂ ↔ ∃ γ : V → G, ψ₂ = ψ₁.gaugeTransform γ :=
  Iff.rfl

/-- Gauge equivalence of edge potentials is an equivalence relation. -/
theorem isGaugeEquiv_equivalence :
    Equivalence (EdgePotential.IsGaugeEquiv (X := X) (G := G)) where
  refl ψ := ⟨1, (gaugeTransform_one ψ).symm⟩
  symm := by
    rintro ψ₁ ψ₂ ⟨γ, rfl⟩
    exact ⟨γ⁻¹, by rw [gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩
  trans := by
    rintro ψ₁ ψ₂ ψ₃ ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
    exact ⟨γ₁ * γ₂, gaugeTransform_mul ψ₁ γ₁ γ₂⟩

end Gauge

/-! ### Group Synchronization and Consistency -/

section Synchronization

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]

/-- A vertex assignment `g : V → G` is a group synchronization solution for `ψ` if
`g d.fst = ψ d * g d.snd` for every dart `d : X.Dart`. -/
@[expose] def IsSyncSolution (ψ : EdgePotential X G) (g : V → G) : Prop :=
  ∀ d : X.Dart, g d.fst = ψ d * g d.snd

theorem isSyncSolution_def (ψ : EdgePotential X G) (g : V → G) :
    ψ.IsSyncSolution g ↔ ∀ d : X.Dart, g d.fst = ψ d * g d.snd :=
  Iff.rfl

/-- Characterization of group synchronization solutions in terms of ordered adjacent pairs. -/
theorem isSyncSolution_iff_adj (ψ : EdgePotential X G) (g : V → G) :
    ψ.IsSyncSolution g ↔ ∀ {u v : V} (h : X.Adj u v), g u = ψ ⟨(u, v), h⟩ * g v := by
  refine ⟨fun hs u v h ↦ hs ⟨(u, v), h⟩, fun hadj d ↦ ?_⟩
  rcases d with ⟨⟨u, v⟩, h⟩
  exact hadj h

theorem isSyncSolution_gaugeTransform_mul_iff (ψ : EdgePotential X G) (γ g : V → G) :
    (ψ.gaugeTransform γ).IsSyncSolution g ↔ ψ.IsSyncSolution (fun v ↦ γ v * g v) := by
  refine ⟨fun hg d ↦ ?_, fun hg d ↦ ?_⟩
  · have hd := hg d
    simp only [gaugeTransform_apply] at hd
    calc
      γ d.fst * g d.fst = γ d.fst * ((γ d.fst)⁻¹ * ψ d * γ d.snd * g d.snd) := by rw [hd]
      _ = ψ d * (γ d.snd * g d.snd) := by simp [mul_assoc]
  · have hd := hg d
    dsimp only at hd
    simp only [gaugeTransform_apply]
    calc
      g d.fst = (γ d.fst)⁻¹ * (γ d.fst * g d.fst) := by simp
      _ = (γ d.fst)⁻¹ * (ψ d * (γ d.snd * g d.snd)) := by rw [hd]
      _ = (γ d.fst)⁻¹ * ψ d * γ d.snd * g d.snd := by simp [mul_assoc]

/-- Gauge transformation by `γ` transports synchronization solutions for `ψ` to
synchronization solutions for `ψ.gaugeTransform γ` via `v ↦ (γ v)⁻¹ * g v`. -/
theorem isSyncSolution_gaugeTransform_iff (ψ : EdgePotential X G) (γ g : V → G) :
    (ψ.gaugeTransform γ).IsSyncSolution (fun v ↦ (γ v)⁻¹ * g v) ↔ ψ.IsSyncSolution g := by
  rw [isSyncSolution_gaugeTransform_mul_iff]
  simp

/-- Bijection between synchronization solutions for `ψ` and for `ψ.gaugeTransform γ`. -/
@[expose] def syncSolutionGaugeEquiv (ψ : EdgePotential X G) (γ : V → G) :
    {g : V → G // ψ.IsSyncSolution g} ≃
      {g : V → G // (ψ.gaugeTransform γ).IsSyncSolution g} where
  toFun g := ⟨fun v ↦ (γ v)⁻¹ * g.val v,
    (ψ.isSyncSolution_gaugeTransform_iff γ g.val).mpr g.property⟩
  invFun g := ⟨fun v ↦ γ v * g.val v,
    (ψ.isSyncSolution_gaugeTransform_mul_iff γ g.val).mp g.property⟩
  left_inv g := Subtype.ext (funext fun v ↦ mul_inv_cancel_left (γ v) (g.val v))
  right_inv g := Subtype.ext (funext fun v ↦ inv_mul_cancel_left (γ v) (g.val v))

theorem gaugeTransform_eq_one_iff (ψ : EdgePotential X G) (γ : V → G) :
    ψ.gaugeTransform γ = 1 ↔ ψ.IsSyncSolution γ := by
  refine ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · have hd := DFunLike.congr_fun h d
    simp only [gaugeTransform_apply, one_apply] at hd
    calc
      γ d.fst = γ d.fst * ((γ d.fst)⁻¹ * ψ d * γ d.snd) := by rw [hd, mul_one]
      _ = ψ d * γ d.snd := by simp [mul_assoc]
  · ext d
    simp only [gaugeTransform_apply, one_apply]
    calc
      (γ d.fst)⁻¹ * ψ d * γ d.snd = (γ d.fst)⁻¹ * (ψ d * γ d.snd) := mul_assoc _ _ _
      _ = (γ d.fst)⁻¹ * γ d.fst := by rw [← h d]
      _ = 1 := inv_mul_cancel _

/-- An edge potential `ψ` is consistent if it admits at least one global group synchronization
solution. -/
@[expose] def IsConsistent (ψ : EdgePotential X G) : Prop :=
  ∃ g : V → G, ψ.IsSyncSolution g

theorem isConsistent_def (ψ : EdgePotential X G) :
    ψ.IsConsistent ↔ ∃ g : V → G, ψ.IsSyncSolution g :=
  Iff.rfl

@[simp]
theorem coboundary_isSyncSolution (g : V → G) :
    (coboundary X g).IsSyncSolution g :=
  fun d ↦ by simp

theorem coboundary_isConsistent (g : V → G) :
    (coboundary X g).IsConsistent :=
  ⟨g, coboundary_isSyncSolution g⟩

/-- An edge potential is consistent if and only if it is gauge-equivalent to the trivial
edge potential `1`. -/
theorem isConsistent_iff_isGaugeEquiv_one (ψ : EdgePotential X G) :
    ψ.IsConsistent ↔ ψ.IsGaugeEquiv 1 := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, (gaugeTransform_eq_one_iff ψ γ).mpr hγ |>.symm⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  exact ⟨γ, (gaugeTransform_eq_one_iff ψ γ).mp hγ.symm⟩

/-- Consistency of an edge potential is invariant under gauge transformations. -/
theorem isConsistent_gaugeTransform_iff (ψ : EdgePotential X G) (γ : V → G) :
    (ψ.gaugeTransform γ).IsConsistent ↔ ψ.IsConsistent := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, (ψ.isSyncSolution_gaugeTransform_mul_iff γ g).mp hg⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact ⟨_, (ψ.isSyncSolution_gaugeTransform_iff γ g).mpr hg⟩

end Synchronization

end EdgePotential

/-! ### Canonical Orientation-Independent Network $G$-Torsor -/

section CanonicalTorsor

/-- Given a vertex `v` incident to an edge `e : X.edgeSet`, the canonical dart of `X`
supported on `e` with initial vertex `v`. -/
@[expose] noncomputable def dartOfMem {V : Type u} {X : _root_.SimpleGraph V}
    (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    {d : X.Dart // d.edge = e.val} :=
  ⟨⟨(v, Sym2.Mem.other hv), by rw [← mem_edgeSet, Sym2.other_spec hv]; exact e.property⟩,
    Sym2.other_spec hv⟩

@[simp]
theorem dartOfMem_fst {V : Type u} {X : _root_.SimpleGraph V}
    (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    (dartOfMem v e hv).val.fst = v :=
  rfl

theorem eq_dartOfMem_of_edge_eq {V : Type u} {X : _root_.SimpleGraph V}
    {v : V} {e : X.edgeSet} (hv : v ∈ (e : Sym2 V))
    (d : X.Dart) (hedge : d.edge = e.val) (hfst : d.fst = v) :
    d = (dartOfMem v e hv).val := by
  have h :=
    (dart_edge_eq_iff d (dartOfMem v e hv).val).mp (hedge.trans (dartOfMem v e hv).property.symm)
  rcases h with rfl | hsymm
  · rfl
  · exfalso
    apply (dartOfMem v e hv).val.fst_ne_snd
    calc
      (dartOfMem v e hv).val.fst = v := rfl
      _ = d.fst := hfst.symm
      _ = (dartOfMem v e hv).val.symm.fst := by rw [hsymm]
      _ = (dartOfMem v e hv).val.snd := rfl

namespace EdgePotential

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]

/-- Equivalence relation on `{d : X.Dart // d.edge = e.1} × G` identifying `(d, p)` with
`(d.symm, ψ d.symm * p)`. -/
@[expose] def edgeSetoid (ψ : EdgePotential X G) (e : X.edgeSet) :
    Setoid ({d : X.Dart // d.edge = e.val} × G) where
  r x y := (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1.val = y.1.val.symm ∧ x.2 = ψ x.1.val * y.2)
  iseqv :=
    { refl := fun _ ↦ Or.inl ⟨rfl, rfl⟩
      symm := by
        rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ (⟨rfl, rfl⟩ | ⟨hd, hp⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · dsimp only at hd hp ⊢
          refine Or.inr ⟨?_, ?_⟩
          · rw [hd, Dart.symm_symm]
          · rw [hp, hd, symm_eq_inv, mul_inv_cancel_left]
      trans := by
        rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ ⟨d₃, p₃⟩ (⟨rfl, rfl⟩ | ⟨hd₁, hp₁⟩) (⟨rfl, rfl⟩ | ⟨hd₂, hp₂⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hd₂, hp₂⟩
        · exact Or.inr ⟨hd₁, hp₁⟩
        · dsimp only at hd₁ hp₁ hd₂ hp₂ ⊢
          refine Or.inl ⟨Subtype.ext ?_, ?_⟩
          · rw [hd₁, hd₂, Dart.symm_symm]
          · rw [hp₁, hp₂, hd₁, symm_eq_inv, inv_mul_cancel_left] }

/-- Transport factor between two darts on the same edge (`1` if equal, `ψ d₁` if opposite). -/
@[expose] noncomputable def dartDiff (ψ : EdgePotential X G) (d₁ d₂ : X.Dart) : G := by
  classical
  exact if d₁ = d₂ then 1 else ψ d₁

private lemma dartDiff_self (ψ : EdgePotential X G) (d : X.Dart) :
    dartDiff ψ d d = 1 := by
  classical
  change (if d = d then 1 else ψ d) = 1
  simp

private lemma dartDiff_of_ne (ψ : EdgePotential X G) {d₁ d₂ : X.Dart} (h : d₁ ≠ d₂) :
    dartDiff ψ d₁ d₂ = ψ d₁ := by
  classical
  change (if d₁ = d₂ then 1 else ψ d₁) = ψ d₁
  simp [h]

private lemma edgeSetoid_iff_dartDiff (ψ : EdgePotential X G) (e : X.edgeSet)
    (x y : {d : X.Dart // d.edge = e.val} × G) :
    (edgeSetoid ψ e).r x y ↔ x.2 = dartDiff ψ x.1.val y.1.val * y.2 := by
  rcases x with ⟨d₁, p₁⟩
  rcases y with ⟨d₂, p₂⟩
  change ((d₁ = d₂ ∧ p₁ = p₂) ∨ (d₁.val = d₂.val.symm ∧ p₁ = ψ d₁.val * p₂)) ↔
    p₁ = dartDiff ψ d₁.val d₂.val * p₂
  by_cases h : d₁ = d₂
  · subst h
    simp [dartDiff_self, (Dart.symm_ne d₁.val).symm]
  · have hne : d₁.val ≠ d₂.val := fun hd ↦ h (Subtype.ext hd)
    have hsymm : d₁.val = d₂.val.symm := by
      rcases (dart_edge_eq_iff d₁.val d₂.val).mp (d₁.property.trans d₂.property.symm) with hd | hd
      · exact False.elim (hne hd)
      · exact hd
    rw [dartDiff_of_ne ψ hne]
    simp [h, hsymm]

private lemma dartDiff_symm (ψ : EdgePotential X G) {e : X.edgeSet}
    (d₁ d₂ : {d : X.Dart // d.edge = e.val}) :
    (dartDiff ψ d₁.val d₂.val)⁻¹ = dartDiff ψ d₂.val d₁.val := by
  by_cases h : d₁ = d₂
  · subst h
    simp [dartDiff_self]
  · have hne₁ : d₁.val ≠ d₂.val := fun hd ↦ h (Subtype.ext hd)
    have hne₂ : d₂.val ≠ d₁.val := hne₁.symm
    have hsymm : d₁.val = d₂.val.symm := by
      rcases (dart_edge_eq_iff d₁.val d₂.val).mp (d₁.property.trans d₂.property.symm) with hd | hd
      · exact False.elim (hne₁ hd)
      · exact hd
    rw [dartDiff_of_ne ψ hne₁, dartDiff_of_ne ψ hne₂, hsymm, symm_eq_inv, inv_inv]

private lemma dartDiff_trans (ψ : EdgePotential X G) {e : X.edgeSet}
    (d₁ d₂ d₃ : {d : X.Dart // d.edge = e.val}) :
    dartDiff ψ d₁.val d₂.val * dartDiff ψ d₂.val d₃.val = dartDiff ψ d₁.val d₃.val := by
  by_cases h₁₂ : d₁ = d₂
  · subst h₁₂
    simp [dartDiff_self]
  · by_cases h₂₃ : d₂ = d₃
    · subst h₂₃
      simp [dartDiff_self]
    · have hne₁₂ : d₁.val ≠ d₂.val := fun hd ↦ h₁₂ (Subtype.ext hd)
      have hne₂₃ : d₂.val ≠ d₃.val := fun hd ↦ h₂₃ (Subtype.ext hd)
      have h₁ : d₁.val = d₂.val.symm :=
        (dart_edge_eq_iff d₁.val d₂.val).mp
          (d₁.property.trans d₂.property.symm) |>.resolve_left hne₁₂
      have h₃ : d₃.val = d₂.val.symm :=
        (dart_edge_eq_iff d₃.val d₂.val).mp
          (d₃.property.trans d₂.property.symm) |>.resolve_left hne₂₃.symm
      have h₁₃ : d₁.val = d₃.val := h₁.trans h₃.symm
      rw [dartDiff_of_ne ψ hne₁₂, dartDiff_of_ne ψ hne₂₃, h₁₃, dartDiff_self, ← h₁₃, h₁,
        symm_eq_inv, inv_mul_cancel]

instance instMulActionEdgeStalk (ψ : EdgePotential X G) (e : X.edgeSet) :
    MulAction Gᵐᵒᵖ (Quotient (edgeSetoid ψ e)) where
  smul g := Quotient.map (fun x ↦ (x.1, x.2 * g.unop)) (by
    rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ (⟨rfl, rfl⟩ | ⟨hd, hp⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · dsimp only at hd hp ⊢
      exact Or.inr ⟨hd, by rw [hp, mul_assoc]⟩)
  one_smul q := by
    induction q using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      exact Or.inl ⟨rfl, mul_one x.2⟩
  mul_smul g₁ g₂ q := by
    induction q using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      exact Or.inl ⟨rfl, (mul_assoc x.2 g₂.unop g₁.unop).symm⟩

@[simp]
theorem edgeStalk_op_smul (ψ : EdgePotential X G) (e : X.edgeSet)
    (d : {d : X.Dart // d.edge = e.val}) (p g : G) :
    Quotient.mk (edgeSetoid ψ e) (d, p) <• g =
      Quotient.mk (edgeSetoid ψ e) (d, p * g) :=
  rfl

noncomputable instance instSDivEdgeStalk (ψ : EdgePotential X G) (e : X.edgeSet) :
    SDiv Gᵐᵒᵖ (Quotient (edgeSetoid ψ e)) where
  sdiv := Quotient.lift₂
    (fun x₁ x₂ ↦ _root_.MulOpposite.op (x₂.2⁻¹ * dartDiff ψ x₂.1.val x₁.1.val * x₁.2))
    (by
      intro x₁ x₂ y₁ y₂ hx hy
      change (edgeSetoid ψ e).r x₁ y₁ at hx
      change (edgeSetoid ψ e).r x₂ y₂ at hy
      rw [edgeSetoid_iff_dartDiff] at hx hy
      congr 1
      rw [hx, hy]
      have hsymm := dartDiff_symm ψ x₂.1 y₂.1
      calc
        (dartDiff ψ x₂.1.val y₂.1.val * y₂.2)⁻¹ * dartDiff ψ x₂.1.val x₁.1.val *
            (dartDiff ψ x₁.1.val y₁.1.val * y₁.2)
          = y₂.2⁻¹ * (dartDiff ψ x₂.1.val y₂.1.val)⁻¹ * dartDiff ψ x₂.1.val x₁.1.val *
              dartDiff ψ x₁.1.val y₁.1.val * y₁.2 := by group
        _ = y₂.2⁻¹ * (dartDiff ψ y₂.1.val x₂.1.val * dartDiff ψ x₂.1.val x₁.1.val) *
              dartDiff ψ x₁.1.val y₁.1.val * y₁.2 := by rw [hsymm]; group
        _ = y₂.2⁻¹ * (dartDiff ψ y₂.1.val x₁.1.val * dartDiff ψ x₁.1.val y₁.1.val) * y₁.2 := by
              rw [dartDiff_trans]; group
        _ = y₂.2⁻¹ * dartDiff ψ y₂.1.val y₁.1.val * y₁.2 := by rw [dartDiff_trans])

noncomputable instance instTorsorEdgeStalk (ψ : EdgePotential X G) (e : X.edgeSet) :
    _root_.Torsor Gᵐᵒᵖ (Quotient (edgeSetoid ψ e)) where
  nonempty :=
    ⟨Quotient.mk (edgeSetoid ψ e) (dartOfMem e.val.out.1 e (Sym2.out_fst_mem e.val), 1)⟩
  sdiv_smul' q₁ q₂ := by
    induction q₁ using Quotient.ind with
    | _ x₁ =>
      induction q₂ using Quotient.ind with
      | _ x₂ =>
        apply Quotient.sound
        change (edgeSetoid ψ e).r
          (x₂.1, x₂.2 * (x₂.2⁻¹ * dartDiff ψ x₂.1.val x₁.1.val * x₁.2)) x₁
        rw [edgeSetoid_iff_dartDiff]
        simp [mul_assoc]
  smul_sdiv' g q := by
    induction g using _root_.MulOpposite.rec' with
    | h g =>
      induction q using Quotient.ind with
      | _ x =>
        change _root_.MulOpposite.op (x.2⁻¹ * dartDiff ψ x.1.val x.1.val * (x.2 * g)) =
          _root_.MulOpposite.op g
        simp [dartDiff_self]

/-- The canonical orientation-independent network `G`-torsor `P^ψ` associated to an edge
potential `ψ` on `X`, with vertex stalks `G`, edge stalks given by the quotient of
`{d : X.Dart // d.edge = e.1} × G` modulo `(d, p) ~ (d.symm, ψ d.symm * p)`, and restriction
maps `res v e hv p := ⟦(dartOfMem v e hv, p)⟧`. -/
@[expose] noncomputable def networkTorsor (ψ : EdgePotential X G) : NetworkTorsor X G where
  vertexStalk _ := G
  edgeStalk e := Quotient (edgeSetoid ψ e)
  res v e hv p := Quotient.mk (edgeSetoid ψ e) (dartOfMem v e hv, p)
  vertexTorsor _ := PaperLib.MulOpposite.instTorsorGroup G
  edgeTorsor e := instTorsorEdgeStalk ψ e
  res_rightAction' _ _ _ _ _ := rfl

theorem networkTorsor_vertexStalk (ψ : EdgePotential X G) (v : V) :
    ψ.networkTorsor.vertexStalk v = G :=
  rfl

@[simp]
theorem networkTorsor_res (ψ : EdgePotential X G) (v : V) (e : X.edgeSet)
    (hv : v ∈ (e : Sym2 V)) (p : G) :
    ψ.networkTorsor.res v e hv p = Quotient.mk (edgeSetoid ψ e) (dartOfMem v e hv, p) :=
  rfl

theorem networkTorsor_res_eq_of_adj (ψ : EdgePotential X G) {u v : V} (h : X.Adj u v)
    (e : X.edgeSet) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) (p : G) :
    ψ.networkTorsor.res u e hu (ψ ⟨(u, v), h⟩ * p) = ψ.networkTorsor.res v e hv p := by
  have he : e.val = s(u, v) := (Sym2.mem_and_mem_iff h.ne).mp ⟨hu, hv⟩
  let d : X.Dart := ⟨(u, v), h⟩
  have hdu : dartOfMem u e hu = ⟨d, he.symm⟩ :=
    Subtype.ext (eq_dartOfMem_of_edge_eq hu d he.symm rfl).symm
  have hdv : dartOfMem v e hv = ⟨d.symm, d.edge_symm.trans he.symm⟩ :=
    Subtype.ext (eq_dartOfMem_of_edge_eq hv d.symm (d.edge_symm.trans he.symm) rfl).symm
  simp only [networkTorsor_res, hdu, hdv]
  exact Quotient.sound (Or.inr ⟨by simp, rfl⟩)

theorem networkTorsor_res_eq_of_adj_inv (ψ : EdgePotential X G) {u v : V} (h : X.Adj u v)
    (e : X.edgeSet) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) (p : G) :
    ψ.networkTorsor.res u e hu p = ψ.networkTorsor.res v e hv ((ψ ⟨(u, v), h⟩)⁻¹ * p) := by
  simpa using networkTorsor_res_eq_of_adj ψ h e hu hv ((ψ ⟨(u, v), h⟩)⁻¹ * p)

theorem networkTorsor_res_injective (ψ : EdgePotential X G) (v : V) (e : X.edgeSet)
    (hv : v ∈ (e : Sym2 V)) :
    Function.Injective (ψ.networkTorsor.res v e hv) := by
  intro p₁ p₂ hp
  have hrel := Quotient.exact hp
  rcases hrel with ⟨_, h⟩ | ⟨hsymm, _⟩
  · exact h
  · exact False.elim ((dartOfMem v e hv).val.symm_ne hsymm.symm)

theorem networkTorsor_edgeStalk_rightTorsorDiff (ψ : EdgePotential X G) (e : X.edgeSet)
    (d₁ d₂ : {d : X.Dart // d.edge = e.val}) (p₁ p₂ : G) :
    rightTorsorDiff (P := ψ.networkTorsor.edgeStalk e)
      (Quotient.mk (edgeSetoid ψ e) (d₁, p₁))
      (Quotient.mk (edgeSetoid ψ e) (d₂, p₂)) =
      p₁⁻¹ * dartDiff ψ d₁.val d₂.val * p₂ := by
  rw [← rightTorsorDiff_rightAction
    (P := ψ.networkTorsor.edgeStalk e)
    (Quotient.mk (edgeSetoid ψ e) (d₁, p₁)) (p₁⁻¹ * dartDiff ψ d₁.val d₂.val * p₂)]
  congr 1
  apply Quotient.sound
  change (edgeSetoid ψ e).r (d₂, p₂) (d₁, p₁ * (p₁⁻¹ * dartDiff ψ d₁.val d₂.val * p₂))
  rw [edgeSetoid_iff_dartDiff]
  dsimp only
  rw [mul_assoc p₁⁻¹ _ p₂, mul_inv_cancel_left, ← mul_assoc, dartDiff_trans, dartDiff_self,
    one_mul]

theorem networkTorsor_res_rightTorsorDiff_of_adj (ψ : EdgePotential X G) {u v : V}
    (h : X.Adj u v) (e : X.edgeSet) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V))
    (p₁ p₂ : G) :
    rightTorsorDiff (ψ.networkTorsor.res u e hu p₁) (ψ.networkTorsor.res v e hv p₂) =
      p₁⁻¹ * ψ ⟨(u, v), h⟩ * p₂ := by
  have he : e.val = s(u, v) := (Sym2.mem_and_mem_iff h.ne).mp ⟨hu, hv⟩
  let d : X.Dart := ⟨(u, v), h⟩
  have hdu : dartOfMem u e hu = ⟨d, he.symm⟩ :=
    Subtype.ext (eq_dartOfMem_of_edge_eq hu d he.symm rfl).symm
  have hdv : dartOfMem v e hv = ⟨d.symm, d.edge_symm.trans he.symm⟩ :=
    Subtype.ext (eq_dartOfMem_of_edge_eq hv d.symm (d.edge_symm.trans he.symm) rfl).symm
  simp only [networkTorsor_res, hdu, hdv]
  rw [networkTorsor_edgeStalk_rightTorsorDiff]
  rw [dartDiff_of_ne ψ (Dart.symm_ne d).symm]

/-- Canonical bijection between global sections of `ψ.networkTorsor` and group
synchronization solutions for `ψ`. -/
@[expose] noncomputable def networkTorsorSectionEquivSync (ψ : EdgePotential X G) :
    ψ.networkTorsor.Section ≃ {g : V → G // ψ.IsSyncSolution g} where
  toFun s :=
    { val := s.val
      property := fun d ↦ by
        have hcomp := s.isCompatible_dart d
        have hres := networkTorsor_res_eq_of_adj ψ d.adj ⟨d.edge, d.edge_mem⟩
          (Sym2.mem_mk_left d.fst d.snd) (Sym2.mem_mk_right d.fst d.snd) (s.val d.snd)
        exact networkTorsor_res_injective ψ d.fst ⟨d.edge, d.edge_mem⟩
          (Sym2.mem_mk_left d.fst d.snd) (hcomp.trans hres.symm) }
  invFun g :=
    NetworkSheaf.Section.ofDart g.val fun d ↦ by
      change ψ.networkTorsor.res d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd)
        (g.val d.fst) = ψ.networkTorsor.res d.snd ⟨d.edge, d.edge_mem⟩
          (Sym2.mem_mk_right d.fst d.snd) (g.val d.snd)
      rw [g.property d]
      exact networkTorsor_res_eq_of_adj ψ d.adj ⟨d.edge, d.edge_mem⟩
        (Sym2.mem_mk_left d.fst d.snd) (Sym2.mem_mk_right d.fst d.snd) (g.val d.snd)
  left_inv s := by
    ext v
    rfl
  right_inv g := Subtype.ext rfl

@[simp]
theorem networkTorsorSectionEquivSync_apply (ψ : EdgePotential X G)
    (s : ψ.networkTorsor.Section) (v : V) :
    (ψ.networkTorsorSectionEquivSync s).val v = s.val v :=
  rfl

@[simp]
theorem networkTorsorSectionEquivSync_symm_apply (ψ : EdgePotential X G)
    (g : {g : V → G // ψ.IsSyncSolution g}) (v : V) :
    (ψ.networkTorsorSectionEquivSync.symm g).val v = g.val v :=
  rfl

theorem nonempty_section_networkTorsor_iff (ψ : EdgePotential X G) :
    Nonempty ψ.networkTorsor.Section ↔ ψ.IsConsistent :=
  ⟨fun ⟨s⟩ ↦ ⟨_, (ψ.networkTorsorSectionEquivSync s).property⟩,
    fun ⟨g, hg⟩ ↦ ⟨ψ.networkTorsorSectionEquivSync.symm ⟨g, hg⟩⟩⟩

/-- Gauge transformation by `γ : V → G` induces an isomorphism of network `G`-torsors
`ψ.networkTorsor ≃ (ψ.gaugeTransform γ).networkTorsor`. -/
@[expose] noncomputable def gaugeEquivNetworkTorsorIso (ψ : EdgePotential X G) (γ : V → G) :
    ψ.networkTorsor.Iso (ψ.gaugeTransform γ).networkTorsor where
  equivV v := (Equiv.mulLeft (γ v)⁻¹ : G ≃ G)
  equivE e :=
    { toFun := Quotient.map (fun x ↦ (x.1, (γ x.1.val.fst)⁻¹ * x.2)) (by
        rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ (⟨rfl, rfl⟩ | ⟨hd, hp⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · dsimp only at hd hp ⊢
          refine Or.inr ⟨hd, ?_⟩
          have hsnd : d₁.val.snd = d₂.val.fst := by
            rw [hd]
            rfl
          simp only [gaugeTransform_apply, hp, hsnd]
          group)
      invFun := Quotient.map (fun x ↦ (x.1, γ x.1.val.fst * x.2)) (by
        rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ (⟨rfl, rfl⟩ | ⟨hd, hp⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · dsimp only at hd hp ⊢
          refine Or.inr ⟨hd, ?_⟩
          have hsnd : d₁.val.snd = d₂.val.fst := by
            rw [hd]
            rfl
          simp only [gaugeTransform_apply] at hp
          calc
            γ d₁.val.fst * p₁
              = γ d₁.val.fst * ((γ d₁.val.fst)⁻¹ * ψ d₁.val * γ d₁.val.snd * p₂) := by rw [hp]
            _ = ψ d₁.val * (γ d₂.val.fst * p₂) := by rw [hsnd]; group)
      left_inv q := by
        induction q using Quotient.ind with
        | _ x =>
          apply Quotient.sound
          exact Or.inl ⟨rfl, by simp⟩
      right_inv q := by
        induction q using Quotient.ind with
        | _ x =>
          apply Quotient.sound
          exact Or.inl ⟨rfl, by simp⟩ }
  comm' _ _ _ _ := rfl
  equivV_rightAction' v (p : G) g := (mul_assoc (γ v)⁻¹ p g).symm
  equivE_rightAction' e q g := by
    induction q using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      exact Or.inl ⟨rfl, (mul_assoc _ _ _).symm⟩

@[simp]
theorem gaugeEquivNetworkTorsorIso_equivV (ψ : EdgePotential X G) (γ : V → G)
    (v : V) (p : G) :
    (ψ.gaugeEquivNetworkTorsorIso γ).equivV v p = (γ v)⁻¹ * p :=
  rfl

@[simp]
theorem gaugeEquivNetworkTorsorIso_equivE (ψ : EdgePotential X G) (γ : V → G)
    (e : X.edgeSet) (d : {d : X.Dart // d.edge = e.val}) (p : G) :
    (ψ.gaugeEquivNetworkTorsorIso γ).equivE e (Quotient.mk (edgeSetoid ψ e) (d, p)) =
      Quotient.mk (edgeSetoid (ψ.gaugeTransform γ) e) (d, (γ d.val.fst)⁻¹ * p) :=
  rfl

/-- Two edge potentials induce isomorphic network `G`-torsors if and only if they are
gauge-equivalent. -/
theorem nonempty_iso_iff_isGaugeEquiv (ψ₁ ψ₂ : EdgePotential X G) :
    Nonempty (ψ₁.networkTorsor.Iso ψ₂.networkTorsor) ↔ ψ₁.IsGaugeEquiv ψ₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, ?_⟩
  · let fV : V → (G ≃ G) := φ.equivV
    have hfV : ∀ (v : V) (p : G), fV v p = fV v 1 * p := fun v p ↦ by
      have hact := φ.equivV_rightAction v ((1 : G) : ψ₁.networkTorsor.vertexStalk v) p
      change fV v ((1 : G) * p) = fV v 1 * p at hact
      rwa [one_mul] at hact
    have hcomm : ∀ (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V)) (p : G),
        φ.equivE e (ψ₁.networkTorsor.res v e hv p) = ψ₂.networkTorsor.res v e hv (fV v p) :=
      fun v e hv p ↦ φ.comm v e hv p
    refine ⟨fun v ↦ (fV v 1)⁻¹, ?_⟩
    ext d
    let e : X.edgeSet := ⟨d.edge, d.edge_mem⟩
    have hu : d.fst ∈ (e : Sym2 V) := Sym2.mem_mk_left d.fst d.snd
    have hv : d.snd ∈ (e : Sym2 V) := Sym2.mem_mk_right d.fst d.snd
    have h1 : ψ₁.networkTorsor.res d.fst e hu (ψ₁ d) =
        ψ₁.networkTorsor.res d.snd e hv ((1 : G) : ψ₁.networkTorsor.vertexStalk d.snd) := by
      simpa using networkTorsor_res_eq_of_adj ψ₁ d.adj e hu hv (1 : G)
    have h2 := congrArg (φ.equivE e) h1
    rw [hcomm d.fst e hu (ψ₁ d), hcomm d.snd e hv 1, hfV d.fst (ψ₁ d)] at h2
    have h3 := networkTorsor_res_eq_of_adj ψ₂ d.adj e hu hv (fV d.snd 1)
    have hinj := networkTorsor_res_injective ψ₂ d.fst e hu (h2.trans h3.symm)
    simp only [gaugeTransform_apply, inv_inv]
    calc
      ψ₂ d = ψ₂ d * fV d.snd 1 * (fV d.snd 1)⁻¹ := by simp
      _ = fV d.fst 1 * ψ₁ d * (fV d.snd 1)⁻¹ := by rw [hinj]
  · rintro ⟨γ, rfl⟩
    exact ⟨ψ₁.gaugeEquivNetworkTorsorIso γ⟩

end EdgePotential

end CanonicalTorsor

/-! ### Explicit Oriented Network $G$-Torsor -/

section OrientedTorsor

/-- An orientation of a simple graph `X` chooses a representative dart for every edge
`e : X.edgeSet`. -/
abbrev DartOrientation {V : Type u} (X : _root_.SimpleGraph V) : Type u :=
  ∀ e : X.edgeSet, {d : X.Dart // d.edge = e.val}

namespace DartOrientation

variable {V : Type u} {X : _root_.SimpleGraph V}

theorem fst_mem (o : DartOrientation X) (e : X.edgeSet) :
    (o e).val.fst ∈ (e : Sym2 V) := by
  have h : (o e).val.fst ∈ (o e).val.edge := Sym2.mem_mk_left _ _
  rwa [(o e).property] at h

theorem snd_mem (o : DartOrientation X) (e : X.edgeSet) :
    (o e).val.snd ∈ (e : Sym2 V) := by
  have h : (o e).val.snd ∈ (o e).val.edge := Sym2.mem_mk_right _ _
  rwa [(o e).property] at h

theorem mem_iff (o : DartOrientation X) {v : V} {e : X.edgeSet} :
    v ∈ (e : Sym2 V) ↔ v = (o e).val.fst ∨ v = (o e).val.snd := by
  have h : v ∈ (o e).val.edge ↔ v = (o e).val.fst ∨ v = (o e).val.snd := Sym2.mem_iff
  rwa [(o e).property] at h

end DartOrientation

namespace EdgePotential

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]

/-- The explicit oriented network `G`-torsor `P^{ψ, o}` associated to an edge potential `ψ`
and a dart orientation `o` on `X`, with all vertex and edge stalks equal to `G` and
restriction `res v e _ p := if v = (o e).1.fst then p else ψ (o e).1 * p`. -/
@[expose] noncomputable def orientedNetworkTorsor (ψ : EdgePotential X G)
    (o : DartOrientation X) :
    NetworkTorsor X G where
  vertexStalk _ := G
  edgeStalk _ := G
  res v e _ p := by
    classical
    exact if v = (o e).val.fst then p else ψ (o e).val * p
  vertexTorsor _ := PaperLib.MulOpposite.instTorsorGroup G
  edgeTorsor _ := PaperLib.MulOpposite.instTorsorGroup G
  res_rightAction' v e _ p g := by
    classical
    change (if v = (o e).val.fst then p * g else ψ (o e).val * (p * g)) =
      (if v = (o e).val.fst then p else ψ (o e).val * p) * g
    split_ifs <;> simp [mul_assoc]

theorem orientedNetworkTorsor_vertexStalk (ψ : EdgePotential X G) (o : DartOrientation X)
    (v : V) :
    (ψ.orientedNetworkTorsor o).vertexStalk v = G :=
  rfl

theorem orientedNetworkTorsor_edgeStalk (ψ : EdgePotential X G) (o : DartOrientation X)
    (e : X.edgeSet) :
    (ψ.orientedNetworkTorsor o).edgeStalk e = G :=
  rfl

@[simp]
theorem orientedNetworkTorsor_res_fst (ψ : EdgePotential X G) (o : DartOrientation X)
    (e : X.edgeSet) (h : (o e).val.fst ∈ (e : Sym2 V)) (p : G) :
    (ψ.orientedNetworkTorsor o).res (o e).val.fst e h p = p := by
  classical
  change (if (o e).val.fst = (o e).val.fst then p else ψ (o e).val * p) = p
  simp

@[simp]
theorem orientedNetworkTorsor_res_snd (ψ : EdgePotential X G) (o : DartOrientation X)
    (e : X.edgeSet) (h : (o e).val.snd ∈ (e : Sym2 V)) (p : G) :
    (ψ.orientedNetworkTorsor o).res (o e).val.snd e h p = ψ (o e).val * p := by
  classical
  change (if (o e).val.snd = (o e).val.fst then p else ψ (o e).val * p) = ψ (o e).val * p
  simp [(o e).val.snd_ne_fst]

/-- Canonical isomorphism between the explicit oriented network `G`-torsor
`ψ.orientedNetworkTorsor o` and the orientation-independent network `G`-torsor
`ψ.networkTorsor`. -/
@[expose] noncomputable def orientedNetworkTorsorIso (ψ : EdgePotential X G)
    (o : DartOrientation X) :
    (ψ.orientedNetworkTorsor o).Iso ψ.networkTorsor where
  equivV _ := Equiv.refl G
  equivE e :=
    ({ toFun := fun p ↦ Quotient.mk (edgeSetoid ψ e) (o e, p)
       invFun := Quotient.lift (fun x ↦ dartDiff ψ (o e).val x.1.val * x.2) (by
         intro x₁ x₂ hx
         change (edgeSetoid ψ e).r x₁ x₂ at hx
         rw [edgeSetoid_iff_dartDiff] at hx
         rw [hx, ← mul_assoc, dartDiff_trans])
       left_inv := fun p ↦ by
         simp [dartDiff_self]
       right_inv := fun q ↦ by
         induction q using Quotient.ind with
         | _ x =>
           exact Quotient.sound
             ((edgeSetoid_iff_dartDiff ψ e (o e, dartDiff ψ (o e).val x.1.val * x.2) x).mpr rfl) } :
      G ≃ Quotient (edgeSetoid ψ e))
  comm' v e hv (p : G) := by
    rcases o.mem_iff.mp hv with rfl | rfl
    · have hdart : dartOfMem (o e).val.fst e hv = o e :=
        Subtype.ext (eq_dartOfMem_of_edge_eq hv (o e).val (o e).property rfl).symm
      rw [orientedNetworkTorsor_res_fst]
      change Quotient.mk (edgeSetoid ψ e) (o e, p) =
        Quotient.mk (edgeSetoid ψ e) (dartOfMem (o e).val.fst e hv, p)
      rw [hdart]
    · have hdart : dartOfMem (o e).val.snd e hv =
          ⟨(o e).val.symm, (o e).val.edge_symm.trans (o e).property⟩ :=
        Subtype.ext (eq_dartOfMem_of_edge_eq hv (o e).val.symm
          ((o e).val.edge_symm.trans (o e).property) rfl).symm
      rw [orientedNetworkTorsor_res_snd]
      change Quotient.mk (edgeSetoid ψ e) (o e, ψ (o e).val * p) =
        Quotient.mk (edgeSetoid ψ e) (dartOfMem (o e).val.snd e hv, p)
      rw [hdart]
      exact Quotient.sound (Or.inr ⟨by simp, rfl⟩)
  equivV_rightAction' _ _ _ := rfl
  equivE_rightAction' _ _ _ := rfl

@[simp]
theorem orientedNetworkTorsorIso_equivV (ψ : EdgePotential X G) (o : DartOrientation X)
    (v : V) (p : G) :
    ((ψ.orientedNetworkTorsorIso o).equivV v : G ≃ G) p = p :=
  rfl

@[simp]
theorem orientedNetworkTorsorIso_equivE (ψ : EdgePotential X G) (o : DartOrientation X)
    (e : X.edgeSet) (p : G) :
    (ψ.orientedNetworkTorsorIso o).equivE e p = Quotient.mk (edgeSetoid ψ e) (o e, p) :=
  rfl

/-- Explicit gauge-equivalence isomorphism between oriented network `G`-torsors
`(ψ.orientedNetworkTorsor o).Iso ((ψ.gaugeTransform γ).orientedNetworkTorsor o)`, acting on
vertex stalks by `p ↦ (γ v)⁻¹ * p` and on edge stalks by `p ↦ (γ (o e).1.fst)⁻¹ * p`. -/
@[expose] noncomputable def orientedGaugeEquivNetworkTorsorIso (ψ : EdgePotential X G)
    (o : DartOrientation X) (γ : V → G) :
    (ψ.orientedNetworkTorsor o).Iso ((ψ.gaugeTransform γ).orientedNetworkTorsor o) where
  equivV v := (Equiv.mulLeft (γ v)⁻¹ : G ≃ G)
  equivE e := (Equiv.mulLeft (γ (o e).val.fst)⁻¹ : G ≃ G)
  comm' v e hv (p : G) := by
    rcases o.mem_iff.mp hv with rfl | rfl
    · have hl : (ψ.orientedNetworkTorsor o).res (o e).val.fst e hv p = p :=
        orientedNetworkTorsor_res_fst ψ o e hv p
      have hr : ((ψ.gaugeTransform γ).orientedNetworkTorsor o).res (o e).val.fst e hv
          ((Equiv.mulLeft (γ (o e).val.fst)⁻¹) p) = (Equiv.mulLeft (γ (o e).val.fst)⁻¹) p :=
        orientedNetworkTorsor_res_fst (ψ.gaugeTransform γ) o e hv _
      exact (congrArg (Equiv.mulLeft (γ (o e).val.fst)⁻¹) hl).trans hr.symm
    · have hl : (ψ.orientedNetworkTorsor o).res (o e).val.snd e hv p = ψ (o e).val * p :=
        orientedNetworkTorsor_res_snd ψ o e hv p
      have hr : ((ψ.gaugeTransform γ).orientedNetworkTorsor o).res (o e).val.snd e hv
          ((Equiv.mulLeft (γ (o e).val.snd)⁻¹) p) =
          (ψ.gaugeTransform γ) (o e).val * ((Equiv.mulLeft (γ (o e).val.snd)⁻¹) p) :=
        orientedNetworkTorsor_res_snd (ψ.gaugeTransform γ) o e hv _
      have hmid : (Equiv.mulLeft (γ (o e).val.fst)⁻¹) (ψ (o e).val * p) =
          (ψ.gaugeTransform γ) (o e).val * ((Equiv.mulLeft (γ (o e).val.snd)⁻¹) p) := by
        simp only [Equiv.coe_mulLeft, gaugeTransform_apply]
        group
      exact (congrArg (Equiv.mulLeft (γ (o e).val.fst)⁻¹) hl).trans (hmid.trans hr.symm)
  equivV_rightAction' v (p : G) g := (mul_assoc (γ v)⁻¹ p g).symm
  equivE_rightAction' e (p : G) g := (mul_assoc (γ (o e).val.fst)⁻¹ p g).symm

@[simp]
theorem orientedGaugeEquivNetworkTorsorIso_equivV (ψ : EdgePotential X G)
    (o : DartOrientation X) (γ : V → G) (v : V) (p : G) :
    (ψ.orientedGaugeEquivNetworkTorsorIso o γ).equivV v p = (γ v)⁻¹ * p :=
  rfl

@[simp]
theorem orientedGaugeEquivNetworkTorsorIso_equivE (ψ : EdgePotential X G)
    (o : DartOrientation X) (γ : V → G) (e : X.edgeSet) (p : G) :
    (ψ.orientedGaugeEquivNetworkTorsorIso o γ).equivE e p = (γ (o e).val.fst)⁻¹ * p :=
  rfl

/-- Canonical bijection between global sections of `ψ.orientedNetworkTorsor o` and group
synchronization solutions for `ψ`. -/
@[expose] noncomputable def orientedNetworkTorsorSectionEquivSync (ψ : EdgePotential X G)
    (o : DartOrientation X) :
    (ψ.orientedNetworkTorsor o).Section ≃ {g : V → G // ψ.IsSyncSolution g} :=
  (ψ.orientedNetworkTorsorIso o).mapSectionEquiv.trans ψ.networkTorsorSectionEquivSync

@[simp]
theorem orientedNetworkTorsorSectionEquivSync_apply (ψ : EdgePotential X G)
    (o : DartOrientation X) (s : (ψ.orientedNetworkTorsor o).Section) (v : V) :
    (ψ.orientedNetworkTorsorSectionEquivSync o s).val v = s.val v :=
  rfl

@[simp]
theorem orientedNetworkTorsorSectionEquivSync_symm_apply (ψ : EdgePotential X G)
    (o : DartOrientation X) (g : {g : V → G // ψ.IsSyncSolution g}) (v : V) :
    (ψ.orientedNetworkTorsorSectionEquivSync o |>.symm g).val v = g.val v :=
  rfl

end EdgePotential

end OrientedTorsor

/-! ### Non-Vacuity Witnesses on `completeGraph (Fin 3)` -/

namespace EdgePotential

/-- Vertex assignment on `Fin 3` valued in the non-abelian group `Equiv.Perm (Fin 3)`. -/
@[expose] def witnessAssignment : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2

/-- A nontrivial consistent edge potential on `completeGraph (Fin 3)` with non-abelian
structure group `Equiv.Perm (Fin 3)`, constructed as the coboundary of a vertex assignment. -/
@[expose] def completeGraphFin3Witness :
    EdgePotential (completeGraph (Fin 3)) (Equiv.Perm (Fin 3)) :=
  coboundary (completeGraph (Fin 3)) witnessAssignment

/-- `completeGraphFin3Witness` is nontrivial (`≠ 1`). -/
theorem completeGraphFin3Witness_ne_one : completeGraphFin3Witness ≠ 1 := by
  intro h
  have hd : completeGraphFin3Witness ⟨(0, 1), by decide⟩ 0 =
      (1 : EdgePotential (completeGraph (Fin 3)) (Equiv.Perm (Fin 3)))
        ⟨(0, 1), by decide⟩ 0 :=
    congrArg (fun φ ↦ φ ⟨(0, 1), by decide⟩ 0) h
  simp [completeGraphFin3Witness, witnessAssignment] at hd

/-- `completeGraphFin3Witness` is consistent. -/
theorem completeGraphFin3Witness_isConsistent : completeGraphFin3Witness.IsConsistent :=
  coboundary_isConsistent witnessAssignment

/-- The network `Equiv.Perm (Fin 3)`-torsor associated to `completeGraphFin3Witness` admits a
global section. -/
theorem nonempty_section_completeGraphFin3Witness :
    Nonempty completeGraphFin3Witness.networkTorsor.Section :=
  (nonempty_section_networkTorsor_iff completeGraphFin3Witness).mpr
    completeGraphFin3Witness_isConsistent

end EdgePotential

end SimpleGraph

end PaperLib
