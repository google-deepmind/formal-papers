module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Topological Group Complexity and Rips Contractibility (under standard Lean axioms)

This module develops `(m - 1)`-connectedness (`TopologicalSpace.IsConnBelow`), topological group
complexity `Group.simplicialComplexity` ($\mathrm{C}_{i,m}(G)$), and (under standard Lean axioms)
Vietoris–Rips complex
contractibility (`SimpleGraph.ripsComplex`). Gromov's equivariant narrow filling disks and the
Bestvina–Mess bounded-join complex (`SimpleGraph.boundedJoinComplex`) are built on top of this
module in `PaperLib.AlgebraicTopology.SimplicialComplex.NarrowFilling` and
`PaperLib.AlgebraicTopology.SimplicialComplex.BoundedJoin`.

## Main declarations

- `TopologicalSpace.IsConnBelow`, `TopologicalSpace.isConnBelow_iff`,
  `TopologicalSpace.IsConnBelow.homotopyEquiv_iff`,
  `TopologicalSpace.IsConnBelow.homeomorph_iff`, `TopologicalSpace.isConnBelow_zero`,
  `TopologicalSpace.IsConnBelow.of_contractibleSpace`,
  `TopologicalSpace.isConnBelow_one_iff`, `TopologicalSpace.IsConnBelow.simplyConnectedSpace`,
  `TopologicalSpace.isConnBelow_of_forall_nullhomotopic_inclusion`:
  `(m - 1)`-connectedness with homotopy-equivalence invariance and compact-inclusion criterion.
- `Group.simplicialComplexity`, `Group.simplicialComplexity_def`,
  `MulEquiv.simplicialComplexity_eq`, `Group.exists_of_simplicialComplexity_lt_top`,
  `Group.simplicialComplexity_le_of`, `Group.simplicialComplexity_punit`,
  `Group.simplicialComplexity_zero`,
  `Group.simplicialComplexity_one_one_finsupp_int_eq_top`: topological complexity
  $\mathrm{C}_{i,m}(G)$, isomorphism invariance, attainment, and `[Nontrivial]` witnesses.
- `SimpleGraph.ripsComplex`, `SimpleGraph.ripsComplex_def`, `SimpleGraph.mem_ripsComplex_iff`,
  `SimpleGraph.ripsComplex_mono`, `SimpleGraph.metricInterval`,
  `SimpleGraph.exists_nullhomotopic_restrict_metricInterval`,
  `SimpleGraph.isConnBelow_ripsComplex`: proved under standard Lean axioms, Vietoris–Rips
  complexes, metric intervals, and contractibility in `δ`-hyperbolic graphs.
-/

@[expose] public section

open Finset Set Topology TauCeti TauCeti.SetLike
open scoped ContinuousMap Topology Topology.Homotopy

universe u

/-! ### 1. `(m - 1)`-Connectedness (`TopologicalSpace.IsConnBelow`) -/

namespace TopologicalSpace

section IsConnBelow

/-- A topological space `X` is `(m - 1)`-connected (`IsConnBelow m X`) if it is nonempty and all
homotopy groups `HomotopyGroup (Fin k) X x` for `k < m` and `x : X` are subsingletons. -/
def IsConnBelow (m : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ (x : X) (k : ℕ), k < m → Subsingleton (HomotopyGroup (Fin k) X x)

/-- Definitional unfolding of `TopologicalSpace.IsConnBelow`. -/
lemma isConnBelow_def (m : ℕ) (X : Type*) [TopologicalSpace X] :
    IsConnBelow m X =
      (Nonempty X ∧ ∀ (x : X) (k : ℕ), k < m → Subsingleton (HomotopyGroup (Fin k) X x)) :=
  rfl

/-- Logical characterization of `TopologicalSpace.IsConnBelow`. -/
@[simp, grind =]
theorem isConnBelow_iff (m : ℕ) (X : Type*) [TopologicalSpace X] :
    IsConnBelow m X ↔
      Nonempty X ∧ ∀ (x : X) (k : ℕ), k < m → Subsingleton (HomotopyGroup (Fin k) X x) :=
  Iff.rfl

/-- `IsConnBelow 0 X` is equivalent to `Nonempty X`. -/
theorem isConnBelow_zero (X : Type*) [TopologicalSpace X] : IsConnBelow 0 X ↔ Nonempty X :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩⟩

/-- `(m - 1)`-connectedness is downward monotone in `m`. -/
theorem IsConnBelow.mono {m n : ℕ} {X : Type*} [TopologicalSpace X] (h : IsConnBelow n X)
    (hmn : m ≤ n) : IsConnBelow m X :=
  ⟨h.1, fun x k hk ↦ h.2 x k (hk.trans_le hmn)⟩

/-- `IsConnBelow` is invariant under homotopy equivalence. -/
theorem IsConnBelow.homotopyEquiv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (m : ℕ) : IsConnBelow m X ↔ IsConnBelow m Y := by
  refine ⟨fun h ↦ ⟨h.1.map e.toFun, fun y k hk ↦ ?_⟩,
    fun h ↦ ⟨h.1.map e.invFun, fun x k hk ↦ ?_⟩⟩
  · exact ⟨fun a b ↦ (HomotopyGroup.equivOfHomotopyEquiv (N := Fin k) e.symm y).injective
      ((h.2 (e.symm.toFun y) k hk).elim _ _)⟩
  · exact ⟨fun a b ↦ (HomotopyGroup.equivOfHomotopyEquiv (N := Fin k) e x).injective
      ((h.2 (e.toFun x) k hk).elim _ _)⟩

/-- `IsConnBelow` is invariant under homeomorphism. -/
theorem IsConnBelow.homeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) : IsConnBelow m X ↔ IsConnBelow m Y :=
  IsConnBelow.homotopyEquiv_iff e.toHomotopyEquiv m

/-- Every contractible space is `(m - 1)`-connected for every `m : ℕ`. -/
theorem IsConnBelow.of_contractibleSpace {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    (m : ℕ) : IsConnBelow m X :=
  ⟨⟨(ContractibleSpace.hequiv_unit (X := X)).some.invFun ()⟩, fun _ _ _ ↦ inferInstance⟩

/-- `IsConnBelow 1 X` holds iff `X` is nonempty and path-connected. -/
theorem isConnBelow_one_iff (X : Type*) [TopologicalSpace X] :
    IsConnBelow 1 X ↔ Nonempty X ∧ PathConnectedSpace X := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hpc⟩ ↦ ⟨hne, fun x k hk ↦ ?_⟩⟩
  · obtain ⟨x⟩ := hne
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mpr (h x 0 Nat.one_pos)
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mp hpc

/-- Every `IsConnBelow 2` space is simply connected. -/
theorem IsConnBelow.simplyConnectedSpace {X : Type*} [TopologicalSpace X] (h : IsConnBelow 2 X) :
    SimplyConnectedSpace X := by
  have hpc : PathConnectedSpace X := ((isConnBelow_one_iff X).mp (h.mono (by omega))).2
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ ↦ ?_⟩
  let γ' : Ω^ (Fin 1) X x :=
    ⟨⟨fun t ↦ γ (t 0), γ.continuous.comp (continuous_apply 0)⟩, fun t ht ↦ by
      rcases ht with ⟨i, hi | hi⟩ <;> rw [Fin.fin_one_eq_zero i] at hi
      · simp [hi]
      · simp [hi]⟩
  obtain ⟨H⟩ := Quotient.exact ((h.2 x 1 (by omega)).elim ⟦γ'⟧ ⟦GenLoop.const⟧)
  let H₀ : ContinuousMap.Homotopy γ.toContinuousMap (Path.refl x).toContinuousMap :=
    { toFun := fun p ↦ H (p.1, fun _ ↦ p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))
      map_zero_left := fun t ↦ H.apply_zero _
      map_one_left := fun t ↦ H.apply_one _ }
  refine ⟨{ toHomotopy := H₀, prop' := ?_ }⟩
  intro s y hy
  rcases hy with rfl | rfl
  · change H (s, fun _ ↦ 0) = γ 0
    exact (H.prop' s (fun _ ↦ 0) ⟨0, Or.inl rfl⟩).trans rfl
  · change H (s, fun _ ↦ 1) = γ 1
    exact (H.prop' s (fun _ ↦ 1) ⟨0, Or.inr rfl⟩).trans rfl

/-- If `X` is nonempty and every compact subset inclusion `s → X` is nullhomotopic, then
`IsConnBelow m X` holds for every `m : ℕ`. -/
theorem isConnBelow_of_forall_nullhomotopic_inclusion {X : Type*} [TopologicalSpace X]
    [hne : Nonempty X]
    (hcompact : ∀ s : Set X, IsCompact s →
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(s, X)).Nullhomotopic) (m : ℕ) :
    IsConnBelow m X := by
  refine ⟨hne, fun x k _ ↦ ?_⟩
  cases k with
  | zero =>
    rw [← TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x]
    refine ⟨hne, fun a b ↦ ?_⟩
    obtain ⟨c, ⟨H⟩⟩ := hcompact ({a, b} : Set X) (Set.toFinite _).isCompact
    exact ⟨(H.evalAt ⟨a, by simp⟩).trans (H.evalAt ⟨b, by simp⟩).symm⟩
  | succ n =>
    refine ⟨fun a b ↦ ?_⟩
    suffices h1 : ∀ u : HomotopyGroup (Fin (n + 1)) X x, u = 1 from (h1 a).trans (h1 b).symm
    intro u; induction u using Quotient.inductionOn with | h p =>
    let s : Set X := Set.range p.val
    have hs : IsCompact s := isCompact_range p.val.continuous
    let x₀ : s := ⟨x, 0, p.property 0 ⟨default, Or.inl rfl⟩⟩
    let q : Ω^ (Fin (n + 1)) s x₀ :=
      ⟨⟨fun z ↦ ⟨p.val z, Set.mem_range_self z⟩, p.val.continuous.subtype_mk _⟩,
        fun z hz ↦ Subtype.ext (p.property z hz)⟩
    have hmap : HomotopyGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(s, X)) rfl
        (⟦q⟧ : HomotopyGroup (Fin (n + 1)) s x₀) = (⟦p⟧ : HomotopyGroup (Fin (n + 1)) X x) := by
      rw [HomotopyGroup.map_mk]
      exact congrArg (Quotient.mk _) (_root_.GenLoop.ext _ _ fun z ↦
        _root_.GenLoop.map_apply _ rfl q z)
    have h1 : (⟦p⟧ : HomotopyGroup (Fin (n + 1)) X x) =
        (1 : HomotopyGroup (Fin (n + 1)) X x) := by
      rw [← hmap]
      exact HomotopyGroup.map_eq_one_of_nullhomotopic (hcompact s hs) rfl ⟦q⟧
    exact h1

/-- Positive `[Nontrivial]` witness: `ℝ` is `(m - 1)`-connected for every `m : ℕ`. -/
theorem isConnBelow_real (m : ℕ) : IsConnBelow m ℝ := IsConnBelow.of_contractibleSpace m

/-- Negative `[Nontrivial]` witness: `Bool` is not `0`-connected (`IsConnBelow 1`). -/
theorem not_isConnBelow_one_bool : ¬ IsConnBelow 1 Bool := by
  rw [isConnBelow_one_iff]
  intro ⟨_, hpc⟩
  obtain ⟨γ⟩ := hpc.joined false true
  have hsub : Set.range γ ⊆ ({false} : Set Bool) :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      (u := ({false} : Set Bool)) (v := ({true} : Set Bool))
      (isOpen_discrete _) (isOpen_discrete _) (Set.disjoint_singleton.mpr (by decide))
      (fun b _ ↦ by cases b <;> simp) ⟨false, Set.mem_range.mpr ⟨0, γ.source⟩, rfl⟩
  have hmem : true ∈ ({false} : Set Bool) := hsub (Set.mem_range.mpr ⟨1, γ.target⟩)
  simp at hmem

end IsConnBelow

end TopologicalSpace

/-! ### 2. Topological Group Complexity `Group.simplicialComplexity` -/

namespace Group

section SimplicialComplexity

open TopologicalSpace AbstractSimplicialComplex

/-- Topological complexity $\mathrm{C}_{i,m}(G)$ of a group `G`: the minimum number of `G`-orbits
of simplices of dimension at most `i` (i.e., `skeletonVolume i` of `L / G`) over all `m`-dimensional
`(m - 1)`-connected abstract simplicial complexes `L` admitting a free cocompact simplicial
`G`-action, valued in `ℕ∞` (`⊤` when `G` is not of type $F_m$). -/
noncomputable def simplicialComplexity (i m : ℕ) (G : Type u) [Group G] : ℕ∞ :=
  ⨅ (V : Type u) (_ : MulAction G V) (L : AbstractSimplicialComplex V)
    (_ : L.dimension ≤ (m : WithBot ℕ∞)) (_ : IsConnBelow m L.Realization)
    (_ : L.IsFreeSimplicialAction G) (_ : (L.quotient G).faces.Finite),
    (L.quotient G).skeletonVolume i

/-- Definitional unfolding of `Group.simplicialComplexity`. -/
lemma simplicialComplexity_def (i m : ℕ) (G : Type u) [Group G] :
    simplicialComplexity i m G =
      ⨅ (V : Type u) (_ : MulAction G V) (L : AbstractSimplicialComplex V)
        (_ : L.dimension ≤ (m : WithBot ℕ∞)) (_ : IsConnBelow m L.Realization)
        (_ : L.IsFreeSimplicialAction G) (_ : (L.quotient G).faces.Finite),
        (L.quotient G).skeletonVolume i := rfl

/-- Upper bound on `Group.simplicialComplexity` from any admissible `G`-complex `L`. -/
theorem simplicialComplexity_le_of {i m : ℕ} {G : Type u} [Group G] {V : Type u} [MulAction G V]
    (L : AbstractSimplicialComplex V) (hdim : L.dimension ≤ (m : WithBot ℕ∞))
    (hconn : IsConnBelow m L.Realization) (hfree : L.IsFreeSimplicialAction G)
    (hfin : (L.quotient G).faces.Finite) :
    simplicialComplexity i m G ≤ (L.quotient G).skeletonVolume i :=
  iInf_le_of_le V <| iInf_le_of_le inferInstance <| iInf_le_of_le L <| iInf_le_of_le hdim <|
    iInf_le_of_le hconn <| iInf_le_of_le hfree <| iInf_le_of_le hfin le_rfl

/-- Attainment lemma: whenever `simplicialComplexity i m G < ⊤`, there exists an admissible
`G`-complex `L` realizing the exact minimum `(L.quotient G).skeletonVolume i`. -/
theorem exists_of_simplicialComplexity_lt_top {i m : ℕ} {G : Type u} [Group G]
    (hlt : simplicialComplexity i m G < ⊤) :
    ∃ (V : Type u) (_ : MulAction G V) (L : AbstractSimplicialComplex V),
      L.dimension ≤ (m : WithBot ℕ∞) ∧ IsConnBelow m L.Realization ∧
      L.IsFreeSimplicialAction G ∧ (L.quotient G).faces.Finite ∧
      (L.quotient G).skeletonVolume i = simplicialComplexity i m G := by
  classical
  let P (k : ℕ) : Prop := ∃ (V : Type u) (_ : MulAction G V) (L : AbstractSimplicialComplex V),
    L.dimension ≤ (m : WithBot ℕ∞) ∧ IsConnBelow m L.Realization ∧
    L.IsFreeSimplicialAction G ∧ (L.quotient G).faces.Finite ∧
    (L.quotient G).skeletonVolume i = k
  have hex : ∃ k : ℕ, P k := by
    by_contra hnone; push Not at hnone
    have htop : simplicialComplexity i m G = ⊤ := top_unique (le_iInf fun V ↦ le_iInf fun _ ↦
      le_iInf fun L ↦ le_iInf fun hd ↦ le_iInf fun hc ↦ le_iInf fun hf ↦ le_iInf fun hfn ↦ by
        by_contra hlt'; rw [not_le, lt_top_iff_ne_top] at hlt'
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt'
        exact hnone k ⟨V, _, L, hd, hc, hf, hfn, hk.symm⟩)
    exact hlt.ne htop
  obtain ⟨V, instM, L, hdim, hconn, hfree, hfin, hk₀⟩ := Nat.find_spec hex
  refine ⟨V, instM, L, hdim, hconn, hfree, hfin, hk₀.trans (le_antisymm ?_ ?_)⟩
  · exact le_iInf fun V' ↦ le_iInf fun _ ↦ le_iInf fun L' ↦ le_iInf fun hd ↦
      le_iInf fun hc ↦ le_iInf fun hf ↦ le_iInf fun hfn ↦ by
        rcases eq_or_ne ((L'.quotient G).skeletonVolume i) ⊤ with heq | hne
        · simp [heq]
        · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
          rw [← hk]; exact Nat.cast_le.mpr (Nat.find_min' hex ⟨V', _, L', hd, hc, hf, hfn, hk.symm⟩)
  · exact hk₀ ▸ simplicialComplexity_le_of L hdim hconn hfree hfin

private lemma simplicialComplexity_le_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (i m : ℕ) : simplicialComplexity i m G ≤ simplicialComplexity i m H := by
  refine le_iInf fun V ↦ le_iInf fun _ ↦ le_iInf fun L ↦ le_iInf fun hdim ↦
    le_iInf fun hconn ↦ le_iInf fun hfree ↦ le_iInf fun hfin ↦ ?_
  let _ : MulAction G V := MulAction.compHom V e.toMonoidHom
  have hfreeG : L.IsFreeSimplicialAction G := by
    refine @IsFreeSimplicialAction.mk V L G _ _ ⟨fun g σ hσ ↦ hfree.smul_mem (e g) hσ⟩
      (fun g σ hσ u hu hgu ↦
        e.injective ((hfree.eq_one_of_smul_mem (e g) hσ u hu hgu).trans e.map_one.symm))
      fun σ τ hσ hτ himg ↦ ?_
    have himgH : (Quotient.mk (MulAction.orbitRel H V) '' (σ : Set V)) =
        (Quotient.mk (MulAction.orbitRel H V) '' (τ : Set V)) := by
      ext q; induction q using Quotient.inductionOn with | h v =>
      have step : ∀ {A B : Finset V},
          (Quotient.mk (MulAction.orbitRel G V) '' (A : Set V)) ⊆
          (Quotient.mk (MulAction.orbitRel G V) '' (B : Set V)) →
          (∃ u ∈ A, orbitQuotMk H u = orbitQuotMk H v) →
          (∃ w ∈ B, orbitQuotMk H w = orbitQuotMk H v) := fun hAB ⟨u, hu, huv⟩ ↦ by
        obtain ⟨h, hh⟩ := Quotient.exact huv
        obtain ⟨w, hw, hwu⟩ := hAB ⟨u, hu, rfl⟩
        obtain ⟨g, hg⟩ := Quotient.exact hwu
        exact ⟨w, hw, Quotient.sound ⟨e g * h, by
          change (e g * h) • v = w; rw [mul_smul]; exact hg ▸ hh ▸ rfl⟩⟩
      exact ⟨fun h ↦ step (by rw [himg]) h, fun h ↦ step (by rw [himg]) h⟩
    obtain ⟨h, hh⟩ := hfree.exists_smul_eq_of_image_mk_eq hσ hτ himgH
    refine ⟨e.symm h, ?_⟩
    rw [hh]; congr 1; ext v; simp [MulAction.compHom_smul_def]
  let qEquiv : MulAction.orbitRel.Quotient G V ≃ MulAction.orbitRel.Quotient H V :=
    { toFun := Quotient.lift (orbitQuotMk H) fun (x y : V) (hxy : MulAction.orbitRel G V x y) ↦
        let ⟨g, hg⟩ := hxy; Quotient.sound (s := MulAction.orbitRel H V) ⟨e g, hg⟩
      invFun := Quotient.lift (orbitQuotMk G) fun (x y : V) (hxy : MulAction.orbitRel H V x y) ↦
        let ⟨h', hh'⟩ := hxy
        Quotient.sound (s := MulAction.orbitRel G V) ⟨e.symm h', by
          change (e.symm h') • y = x
          simpa [MulAction.compHom_smul_def] using hh'⟩
      left_inv := fun q ↦ by induction q using Quotient.inductionOn with | h _ => rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn with | h _ => rfl }
  classical
  let fEquiv : (L.quotient G).faces ≃ (L.quotient H).faces :=
    { toFun := fun s ↦ ⟨s.val.image qEquiv, by
        obtain ⟨σ, hσ, hs⟩ := mem_quotient_iff_image.mp s.property
        exact mem_quotient_iff_image.mpr ⟨σ, hσ, by
          rw [← hs, Finset.image_image]; ext q; simp [qEquiv]⟩⟩
      invFun := fun s ↦ ⟨s.val.image qEquiv.symm, by
        obtain ⟨σ, hσ, hs⟩ := mem_quotient_iff_image.mp s.property
        exact mem_quotient_iff_image.mpr ⟨σ, hσ, by
          rw [← hs, Finset.image_image]; ext q; simp [qEquiv]⟩⟩
      left_inv := fun s ↦ Subtype.ext <| by simp [Finset.image_image]
      right_inv := fun s ↦ Subtype.ext <| by simp [Finset.image_image] }
  let _ : Finite (L.quotient H).faces := hfin.to_subtype
  have hfinG : (L.quotient G).faces.Finite := Finite.of_equiv _ fEquiv.symm
  have hvol : (L.quotient G).skeletonVolume i = (L.quotient H).skeletonVolume i := by
    rw [skeletonVolume_def, skeletonVolume_def, simplicialVolume_def, simplicialVolume_def]
    refine ENat.card_congr ⟨fun s ↦ ⟨fEquiv ⟨s.val, skeleton_le _ i s.property⟩, ?_⟩,
      fun s ↦ ⟨fEquiv.symm ⟨s.val, skeleton_le _ i s.property⟩, ?_⟩,
      fun s ↦ Subtype.ext (by dsimp [fEquiv]; simp [Finset.image_image]),
      fun s ↦ Subtype.ext (by dsimp [fEquiv]; simp [Finset.image_image])⟩
    · obtain ⟨hs, hc⟩ := mem_skeleton.mp s.property
      exact mem_skeleton.mpr ⟨(fEquiv ⟨s.val, hs⟩).property, by
        simpa [fEquiv, Finset.card_image_of_injective _ qEquiv.injective] using hc⟩
    · obtain ⟨hs, hc⟩ := mem_skeleton.mp s.property
      exact mem_skeleton.mpr ⟨(fEquiv.symm ⟨s.val, hs⟩).property, by
        simpa [fEquiv, Finset.card_image_of_injective _ qEquiv.symm.injective] using hc⟩
  exact hvol ▸ simplicialComplexity_le_of L hdim hconn hfreeG hfinG

/-- `Group.simplicialComplexity` is invariant under group isomorphism. -/
theorem _root_.MulEquiv.simplicialComplexity_eq {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (i m : ℕ) : simplicialComplexity i m G = simplicialComplexity i m H :=
  le_antisymm (simplicialComplexity_le_of_mulEquiv e i m)
    (simplicialComplexity_le_of_mulEquiv e.symm i m)

private lemma one_le_skeletonVolume_of_isConnBelow {G : Type u} [Group G] {V : Type u}
    [MulAction G V] (L : AbstractSimplicialComplex V) {m : ℕ}
    (hconn : IsConnBelow m L.Realization) (i : ℕ) : 1 ≤ (L.quotient G).skeletonVolume i := by
  obtain ⟨x⟩ := hconn.1; obtain ⟨v, _⟩ := (L.isRelLowerSet_faces (L.support_mem x)).1
  have : Nonempty (MulAction.orbitRel.Quotient G V) := ⟨orbitQuotMk G v⟩
  exact Order.one_le_iff_pos.mpr ((L.quotient G).skeletonVolume_pos_of_nonempty i)

/-- For the trivial group `PUnit`, `simplicialComplexity i m PUnit = 1` for all `i, m`. -/
@[simp]
theorem simplicialComplexity_punit (i m : ℕ) : simplicialComplexity i m PUnit.{u + 1} = 1 := by
  refine le_antisymm ?_ (le_iInf fun V ↦ le_iInf fun _ ↦ le_iInf fun L ↦ le_iInf fun _ ↦
    le_iInf fun hc ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ one_le_skeletonVolume_of_isConnBelow L hc i)
  let L : AbstractSimplicialComplex PUnit.{u + 1} := ⊥
  have hdim : L.dimension ≤ (m : WithBot ℕ∞) := by
    rw [dimension_le_iff]; intro σ hσ; obtain ⟨v, rfl⟩ := mem_bot.mp hσ; simp
  have : ContractibleSpace L.Realization :=
    contractibleSpace_realization_of_isCone ⟨L.singleton_mem PUnit.unit, fun σ hσ ↦ by
      obtain ⟨v, rfl⟩ := mem_bot.mp hσ; simpa [Subsingleton.elim v PUnit.unit] using hσ⟩
  have hfree : L.IsFreeSimplicialAction PUnit.{u + 1} :=
    @IsFreeSimplicialAction.mk _ L _ _ _ ⟨fun g σ h ↦ by
        obtain ⟨v, rfl⟩ := mem_bot.mp h
        obtain rfl : g = 1 := Subsingleton.elim g 1
        exact mem_bot.mpr ⟨v, by ext x; simp⟩⟩
      (fun g _ _ _ _ _ ↦ Subsingleton.elim g 1) fun σ τ hσ hτ _ ↦ ⟨1, by
        obtain ⟨u, rfl⟩ := mem_bot.mp hσ; obtain ⟨v, rfl⟩ := mem_bot.mp hτ
        simp [Subsingleton.elim u v]⟩
  have hvol : (L.quotient PUnit.{u + 1}).skeletonVolume i ≤ 1 := by
    rw [skeletonVolume_def, simplicialVolume_def]
    have hle : ENat.card ((L.quotient PUnit.{u + 1}).skeleton i).faces ≤ ENat.card Unit :=
      ENat.card_le_card_of_injective (f := fun _ ↦ ()) fun s₁ s₂ _ ↦ Subtype.ext <| by
        classical
        obtain ⟨hs₁, _⟩ := mem_skeleton.mp s₁.property; obtain ⟨hs₂, _⟩ :=
            mem_skeleton.mp s₂.property
        obtain ⟨σ₁, hσ₁, h1⟩ := mem_quotient_iff_image.mp hs₁
        obtain ⟨σ₂, hσ₂, h2⟩ := mem_quotient_iff_image.mp hs₂
        obtain ⟨u, rfl⟩ := mem_bot.mp hσ₁; obtain ⟨v, rfl⟩ := mem_bot.mp hσ₂
        rw [← h1, ← h2]
    simpa using hle
  exact (simplicialComplexity_le_of L hdim (IsConnBelow.of_contractibleSpace m) hfree
    (Set.toFinite _)).trans hvol

/-- For every group `G` and `i : ℕ`, `simplicialComplexity i 0 G = 1`. -/
@[simp]
theorem simplicialComplexity_zero (i : ℕ) (G : Type u) [Group G] :
    simplicialComplexity i 0 G = 1 := by
  refine le_antisymm ?_ (le_iInf fun V ↦ le_iInf fun _ ↦ le_iInf fun L ↦ le_iInf fun _ ↦
    le_iInf fun hc ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ one_le_skeletonVolume_of_isConnBelow L hc i)
  let L : AbstractSimplicialComplex G := ⊥
  have hdim : L.dimension ≤ (0 : WithBot ℕ∞) := by
    rw [dimension_le_iff]; intro σ hσ; obtain ⟨v, rfl⟩ := mem_bot.mp hσ; simp
  have hconn : IsConnBelow 0 L.Realization := (isConnBelow_zero _).mpr ⟨L.vertex 1⟩
  have hfree : L.IsFreeSimplicialAction G :=
    @IsFreeSimplicialAction.mk _ L G _ _
      ⟨fun g σ hσ ↦ by obtain ⟨v, rfl⟩ := mem_bot.mp hσ; exact mem_bot.mpr ⟨g • v, by simp⟩⟩
      (fun g σ hσ u hu hgu ↦ by
        obtain ⟨v, rfl⟩ := mem_bot.mp hσ; rw [Finset.mem_singleton.mp hu] at hgu
        have hmul : g * v = 1 * v := by simpa using Finset.mem_singleton.mp hgu
        exact mul_right_cancel hmul)
      fun σ τ hσ hτ _ ↦ by
        obtain ⟨u, rfl⟩ := mem_bot.mp hσ; obtain ⟨v, rfl⟩ := mem_bot.mp hτ
        exact ⟨v * u⁻¹, by simp⟩
  have hsubQ : Subsingleton (MulAction.orbitRel.Quotient G G) := ⟨fun q₁ q₂ ↦ by
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    exact Quotient.sound ⟨a * b⁻¹, by change (a * b⁻¹) * b = a; group⟩⟩
  have hvol : (L.quotient G).skeletonVolume i ≤ 1 := by
    rw [skeletonVolume_def, simplicialVolume_def]
    have hle : ENat.card ((L.quotient G).skeleton i).faces ≤ ENat.card Unit :=
      ENat.card_le_card_of_injective (f := fun _ ↦ ()) fun s₁ s₂ _ ↦ Subtype.ext <| by
        classical
        obtain ⟨hs₁, _⟩ := mem_skeleton.mp s₁.property; obtain ⟨hs₂, _⟩ :=
            mem_skeleton.mp s₂.property
        obtain ⟨σ₁, hσ₁, h1⟩ := mem_quotient_iff_image.mp hs₁
        obtain ⟨σ₂, hσ₂, h2⟩ := mem_quotient_iff_image.mp hs₂
        obtain ⟨u, rfl⟩ := mem_bot.mp hσ₁; obtain ⟨v, rfl⟩ := mem_bot.mp hσ₂
        rw [← h1, ← h2]; simp [Subsingleton.elim (orbitQuotMk G u) (orbitQuotMk G v)]
    simpa using hle
  exact (simplicialComplexity_le_of L hdim hconn hfree (Set.toFinite _)).trans hvol

private lemma oneSkeleton_connected_of_pathConnectedSpace {V : Type*}
    (L : AbstractSimplicialComplex V) [hpc : PathConnectedSpace L.Realization] :
    L.oneSkeleton.Connected := by
  classical
  obtain ⟨x₀⟩ := hpc.nonempty; obtain ⟨u₀, _⟩ := (L.isRelLowerSet_faces (L.support_mem x₀)).1
  let _ : Nonempty V := ⟨u₀⟩
  refine ⟨fun u v ↦ ?_⟩
  let U : Set L.Realization := {x | ∃ w ∈ x.val.support, L.oneSkeleton.Reachable u w}
  have hclopen : IsClopen U := by
    have step : ∀ (σ : Face L), faceInclusion L σ ⁻¹' U = ∅ ∨
        faceInclusion L σ ⁻¹' U = Set.univ := fun σ ↦ by
      by_cases hex : ∃ w ∈ σ.val, L.oneSkeleton.Reachable u w
      · right; ext y; simp only [Set.mem_preimage, Set.mem_univ, iff_true, U]
        obtain ⟨w₀, hw₀, hreach⟩ := hex
        obtain ⟨w, hw⟩ := (L.isRelLowerSet_faces (L.support_mem (faceInclusion L σ y))).1
        have hwσ : w ∈ σ.val :=
          StandardSimplex.support_subset y (by simpa [faceInclusion_val] using hw)
        refine ⟨w, hw, hreach.trans ?_⟩
        by_cases hww : w₀ = w
        · subst hww; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable <| oneSkeleton_adj.mpr ⟨hww,
            L.isRelLowerSet_faces.mem_of_le σ.property (fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption) (Finset.insert_nonempty _ _)⟩
      · left; ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, U]
        rintro ⟨w, hw, hreach⟩
        exact hex ⟨w, StandardSimplex.support_subset y (by simpa [faceInclusion_val] using hw),
          hreach⟩
    refine ⟨?_, ?_⟩
    · rw [isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [h]
      · exact isClosed_empty
      · exact isClosed_univ
    · rw [← isClosed_compl_iff, isClosed_iff_faceInclusion]; intro σ
      rcases step σ with h | h <;> rw [Set.preimage_compl, h]
      · rw [compl_empty]; exact isClosed_univ
      · rw [compl_univ]; exact isClosed_empty
  obtain ⟨γ⟩ := hpc.joined (L.vertex u) (L.vertex v)
  have huU : L.vertex u ∈ U := ⟨u, by simp, SimpleGraph.Reachable.refl u⟩
  have hsub : Set.range γ ⊆ U :=
    (isConnected_range γ.continuous).isPreconnected.subset_left_of_subset_union
      hclopen.isOpen hclopen.compl.isOpen disjoint_compl_right
      (fun x _ ↦ em (x ∈ U)) ⟨L.vertex u, Set.mem_range.mpr ⟨0, γ.source⟩, huU⟩
  have hvU : L.vertex v ∈ U := hsub (Set.mem_range.mpr ⟨1, γ.target⟩)
  obtain ⟨w, hw, hreach⟩ := hvU
  have : w = v := by simpa using hw
  exact this ▸ hreach

/-- Negative `[Nontrivial]` witness: the non-finitely-generated free abelian group
`Multiplicative (ℕ →₀ ℤ)` satisfies
`Group.simplicialComplexity 1 1 (Multiplicative (ℕ →₀ ℤ)) = ⊤`. -/
theorem simplicialComplexity_one_one_finsupp_int_eq_top :
    simplicialComplexity 1 1 (Multiplicative (ℕ →₀ ℤ)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨V, _, L, _, hconn, hfree, hfin, _⟩ :=
    exists_of_simplicialComplexity_lt_top (lt_top_iff_ne_top.mpr hne)
  have hpc : PathConnectedSpace L.Realization := ((isConnBelow_one_iff _).mp hconn).2
  have hXconn : L.oneSkeleton.Connected := oneSkeleton_connected_of_pathConnectedSpace L
  let pickFace (s : Finset (MulAction.orbitRel.Quotient (Multiplicative (ℕ →₀ ℤ)) V)) :
      Finset V :=
    if h : s ∈ (L.quotient (Multiplicative (ℕ →₀ ℤ))).faces then
      (mem_quotient_iff_image.mp h).choose
    else ∅
  let V₀ : Finset V := (hfin.toFinset.image pickFace).biUnion id
  have hR_rep : ∀ v : V, ∃ r ∈ V₀, ∃ g : Multiplicative (ℕ →₀ ℤ), g • r = v := fun v ↦ by
    let s : Finset (MulAction.orbitRel.Quotient (Multiplicative (ℕ →₀ ℤ)) V) := {orbitQuotMk _ v}
    have hs : s ∈ (L.quotient (Multiplicative (ℕ →₀ ℤ))).faces :=
      mem_quotient_iff_image.mpr ⟨{v}, L.singleton_mem v, by simp [s]⟩
    obtain ⟨_, hs_eq⟩ := (mem_quotient_iff_image.mp hs).choose_spec
    have hvmem : orbitQuotMk (Multiplicative (ℕ →₀ ℤ)) v ∈ s := Finset.mem_singleton_self _
    have hpk : pickFace s = (mem_quotient_iff_image.mp hs).choose := by simp [pickFace, hs]
    rw [← hs_eq] at hvmem
    obtain ⟨r, hrσ, hrq⟩ := Finset.mem_image.mp hvmem; obtain ⟨g, hg⟩ := Quotient.exact hrq
    exact ⟨r, Finset.mem_biUnion.mpr ⟨pickFace s, Finset.mem_image.mpr
      ⟨s, hfin.mem_toFinset.mpr hs, rfl⟩, hpk ▸ hrσ⟩, g⁻¹, by rw [← hg]; simp⟩
  have hV₀_edge : ∀ u v : V, L.oneSkeleton.Adj u v →
      ∃ a ∈ V₀, ∃ b ∈ V₀, ∃ k : Multiplicative (ℕ →₀ ℤ), k • a = u ∧ k • b = v := fun u v huv ↦ by
    obtain ⟨_, huvL⟩ := oneSkeleton_adj.mp huv
    let s : Finset (MulAction.orbitRel.Quotient (Multiplicative (ℕ →₀ ℤ)) V) :=
      {orbitQuotMk _ u, orbitQuotMk _ v}
    have hs : s ∈ (L.quotient (Multiplicative (ℕ →₀ ℤ))).faces :=
      mem_quotient_iff_image.mpr ⟨{u, v}, huvL, by simp [s]⟩
    have hspec := (mem_quotient_iff_image.mp hs).choose_spec
    let σ := (mem_quotient_iff_image.mp hs).choose
    have hpk : pickFace s = σ := by simp [pickFace, hs, σ]
    have himg : (Quotient.mk (MulAction.orbitRel (Multiplicative (ℕ →₀ ℤ)) V) '' (σ : Set V)) =
        (Quotient.mk (MulAction.orbitRel (Multiplicative (ℕ →₀ ℤ)) V) ''
          (({u, v} : Finset V) : Set V)) := by
      rw [← Finset.coe_image, ← Finset.coe_image, hspec.2]; simp [s]
    obtain ⟨k, hk⟩ := hfree.exists_smul_eq_of_image_mk_eq hspec.1 huvL himg
    have hu_in : u ∈ σ.map ⟨(k • ·), MulAction.injective k⟩ := hk ▸ Finset.mem_insert_self u {v}
    have hv_in : v ∈ σ.map ⟨(k • ·), MulAction.injective k⟩ :=
      hk ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu_in; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv_in
    refine ⟨a, Finset.mem_biUnion.mpr ⟨pickFace s, Finset.mem_image.mpr
      ⟨s, hfin.mem_toFinset.mpr hs, rfl⟩, hpk ▸ ha⟩,
      b, Finset.mem_biUnion.mpr ⟨pickFace s, Finset.mem_image.mpr
      ⟨s, hfin.mem_toFinset.mpr hs, rfl⟩, hpk ▸ hb⟩, k, rfl, rfl⟩
  let stepRel : V₀ × V₀ → Set (Multiplicative (ℕ →₀ ℤ)) := fun p ↦ {h | h • p.1.val = p.2.val}
  have hsub : ∀ p : V₀ × V₀, (stepRel p).Subsingleton := fun p h₁ hh₁ h₂ hh₂ ↦ by
    have heq : (h₁⁻¹ * h₂) • p.1.val = p.1.val := by rw [mul_smul, hh₂, ← hh₁, inv_smul_smul]
    exact eq_of_inv_mul_eq_one (IsFreeSimplicialAction.eq_one_of_smul_vertex_eq L heq)
  have hfinS : (⋃ p : V₀ × V₀, stepRel p).Finite := Set.finite_iUnion fun p ↦ (hsub p).finite
  let S : Finset (Multiplicative (ℕ →₀ ℤ)) := hfinS.toFinset
  let rep (v : V) : V := (hR_rep v).choose
  let gOf (v : V) : Multiplicative (ℕ →₀ ℤ) := (hR_rep v).choose_spec.2.choose
  have hgOf : ∀ v, rep v ∈ V₀ ∧ gOf v • rep v = v := fun v ↦
    ⟨(hR_rep v).choose_spec.1, (hR_rep v).choose_spec.2.choose_spec⟩
  have hwalk : ∀ {u v : V}, L.oneSkeleton.Walk u v →
      (gOf u)⁻¹ * gOf v ∈ Subgroup.closure (S : Set (Multiplicative (ℕ →₀ ℤ))) := by
    intro u v p; induction p with
    | nil => simp
    | @cons u w v hadj q ih =>
      obtain ⟨a, ha, b, hb, k, hka, hkb⟩ := hV₀_edge u w hadj
      have h1 : (gOf u)⁻¹ * k ∈ S := hfinS.mem_toFinset.mpr <| Set.mem_iUnion.mpr
        ⟨⟨⟨a, ha⟩, ⟨rep u, (hgOf u).1⟩⟩, by
          simp only [stepRel, Set.mem_ofPred_eq, mul_smul, hka]
          exact inv_smul_eq_iff.mpr (hgOf u).2.symm⟩
      have h2 : k⁻¹ * gOf w ∈ S := hfinS.mem_toFinset.mpr <| Set.mem_iUnion.mpr
        ⟨⟨⟨rep w, (hgOf w).1⟩, ⟨b, hb⟩⟩, by
          simp only [stepRel, Set.mem_ofPred_eq, mul_smul]
          rw [(hgOf w).2, ← hkb, inv_smul_smul]⟩
      have heq : (gOf u)⁻¹ * gOf v = ((gOf u)⁻¹ * k) * (k⁻¹ * gOf w) * ((gOf w)⁻¹ * gOf v) := by
        group
      rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure h1)
        (Subgroup.subset_closure h2)) ih
  obtain ⟨v₀⟩ := hXconn.nonempty
  let r₀ := rep v₀
  have hr₀ : r₀ ∈ V₀ := (hgOf v₀).1
  have hgen : ∀ g : Multiplicative (ℕ →₀ ℤ),
      g ∈ Subgroup.closure (S : Set (Multiplicative (ℕ →₀ ℤ))) := fun g ↦ by
    obtain ⟨p⟩ := hXconn r₀ (g • r₀)
    have hg1 : gOf r₀ ∈ S := hfinS.mem_toFinset.mpr <| Set.mem_iUnion.mpr
      ⟨⟨⟨rep r₀, (hgOf r₀).1⟩, ⟨r₀, hr₀⟩⟩, (hgOf r₀).2⟩
    have hg2 : g⁻¹ * gOf (g • r₀) ∈ S := hfinS.mem_toFinset.mpr <| Set.mem_iUnion.mpr
      ⟨⟨⟨rep (g • r₀), (hgOf _).1⟩, ⟨r₀, hr₀⟩⟩, by
        simp only [stepRel, Set.mem_ofPred_eq, mul_smul, (hgOf (g • r₀)).2, inv_smul_smul]⟩
    have heq : g = gOf r₀ * ((gOf r₀)⁻¹ * gOf (g • r₀)) * (g⁻¹ * gOf (g • r₀))⁻¹ := by group
    rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure hg1) (hwalk p))
      (Subgroup.inv_mem _ (Subgroup.subset_closure hg2))
  let N : ℕ := (S.biUnion fun s ↦ s.toAdd.support).sup id + 1
  have hzero : ∀ x ∈ Subgroup.closure (S : Set (Multiplicative (ℕ →₀ ℤ))), x.toAdd N = 0 :=
    fun x hx ↦ Subgroup.closure_induction
      (fun s hs ↦ Finsupp.notMem_support_iff.mp fun hmem ↦ by
        have hle : N ≤ (S.biUnion fun t ↦ t.toAdd.support).sup id :=
          Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨s, hs, hmem⟩)
        dsimp only [N] at hle; omega)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]) hx
  have hbad := hzero (Multiplicative.ofAdd (Finsupp.single N 1)) (hgen _)
  simp at hbad

end SimplicialComplexity

end Group

/-! ### 3. Vietoris–Rips Complexes, Rips Contractibility, and Gromov Narrow Filling Disks -/

namespace SimpleGraph

section RipsComplex

variable {V : Type*}

/-- The Vietoris–Rips complex `X.ripsComplex d` of a simple graph `X` at scale `d : ℕ`:
nonempty finite sets of pairwise reachable vertices at graph distance at most `d`. -/
def ripsComplex (X : SimpleGraph V) (d : ℕ) : AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, X.Reachable u v ∧ X.dist u v ≤ d}
  isRelLowerSet_faces := fun {_} ⟨hne, h⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, fun u hu v hv ↦ h u (hτσ hu) v (hτσ hv)⟩⟩
  singleton_mem v := ⟨⟨v, Finset.mem_singleton_self v⟩, fun u hu w hw ↦ by
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
    exact ⟨Reachable.refl _, by simp⟩⟩

/-- Definitional unfolding of `SimpleGraph.ripsComplex`. -/
lemma ripsComplex_def (X : SimpleGraph V) (d : ℕ) :
    (X.ripsComplex d).faces =
      {σ : Finset V | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, X.Reachable u v ∧ X.dist u v ≤ d} := rfl

/-- Membership characterization for `SimpleGraph.ripsComplex`. -/
@[simp, grind =]
theorem mem_ripsComplex_iff (X : SimpleGraph V) (d : ℕ) (σ : Finset V) :
    σ ∈ X.ripsComplex d ↔ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, X.Reachable u v ∧ X.dist u v ≤ d :=
  Iff.rfl

/-- `SimpleGraph.ripsComplex` is monotone in the scale parameter `d`. -/
theorem ripsComplex_mono (X : SimpleGraph V) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    X.ripsComplex d₁ ≤ X.ripsComplex d₂ := fun _ ⟨hne, hσ⟩ ↦
  ⟨hne, fun u hu v hv ↦ ⟨(hσ u hu v hv).1, (hσ u hu v hv).2.trans h⟩⟩

/-- An isometric graph action induces a simplicial action on `X.ripsComplex d`. -/
instance IsIsometricAction.ripsComplex (X : SimpleGraph V) (G : Type*) [Group G] [MulAction G V]
    [X.IsIsometricAction G] (d : ℕ) : (X.ripsComplex d).IsSimplicialAction G where
  smul_mem g _ hσ := ⟨Finset.Nonempty.map hσ.1, fun _ hu _ hv ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hr, hd⟩ := hσ.2 a ha b hb
    exact ⟨hr.map (X.mulActionIso (G := G) g).toHom, by simpa [dist_smul] using hd⟩⟩

/-- Metric interval `I(v₀, S) = {w | ∃ y ∈ S, dist v₀ w + dist w y = dist v₀ y}` in `X`. -/
def metricInterval (X : SimpleGraph V) (v₀ : V) (S : Finset V) : Set V :=
  {w : V | ∃ y ∈ S, X.dist v₀ w + X.dist w y = X.dist v₀ y}

lemma mem_metricInterval_self {X : SimpleGraph V} {v₀ : V} {S : Finset V} (hS : S.Nonempty) :
    v₀ ∈ metricInterval X v₀ S :=
  let ⟨y, hy⟩ := hS; ⟨y, hy, by simp⟩

lemma subset_metricInterval_self {X : SimpleGraph V} (v₀ : V) (S : Finset V) :
    (S : Set V) ⊆ metricInterval X v₀ S :=
  fun y hy ↦ ⟨y, hy, by simp⟩

private lemma dist_getVert_add_le {X : SimpleGraph V} (hconn : X.Connected) {u v : V}
    (p : X.Walk u v) (i : ℕ) :
    ∀ k : ℕ, i + k ≤ p.length → X.dist (p.getVert i) (p.getVert (i + k)) ≤ k
  | 0, _ => by simp
  | k + 1, hik => by
    have hadj : X.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) :=
      p.adj_getVert_succ (by omega)
    have htri := hconn.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    have h1 : X.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    have ih := dist_getVert_add_le hconn p i k (by omega)
    rw [← Nat.add_assoc]; omega

private lemma dist_getVert_eq {X : SimpleGraph V} (hconn : X.Connected) {u v : V} {p : X.Walk u v}
    (hp : p.length = X.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    X.dist u (p.getVert i) = i ∧ X.dist (p.getVert i) v = p.length - i := by
  have h1 := dist_getVert_add_le hconn p 0 i (by simpa using hi)
  rw [p.getVert_zero, Nat.zero_add] at h1
  have h2 := dist_getVert_add_le hconn p i (p.length - i) (by omega)
  rw [Nat.add_sub_of_le hi, p.getVert_length] at h2
  have htri := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v)
  omega

section MetricIntervalNullhomotopy

attribute [local instance] Classical.decEq

private lemma nullhomotopic_restrict_metricInterval_aux (X : SimpleGraph V)
    [hconn : Fact X.Connected] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (v₀ : V) (S : Finset V) {d : ℕ} (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) :
    ∀ (n : ℕ) (T : Finset V), v₀ ∈ T → ∀ (hTS : (T : Set V) ⊆ metricInterval X v₀ S),
      (∑ z ∈ T, X.dist v₀ z) ≤ n →
      (AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d)
        hTS).realizationMap.Nullhomotopic := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro T hv₀ hTS hsum
  let k := ⌊2 * δ⌋₊ + 1
  have hk_gt : 2 * δ < (k : ℝ) := by
    have := Nat.lt_floor_add_one (2 * δ); push_cast [k]; exact this
  by_cases hball : ∀ z ∈ T, X.dist v₀ z < k
  · have hcone : PreAbstractSimplicialComplex.IsCone
        ((X.ripsComplex d).restrict (T : Set V)).toPreAbstractSimplicialComplex ⟨v₀, hv₀⟩ := by
      refine ⟨((X.ripsComplex d).restrict _).singleton_mem ⟨v₀, hv₀⟩, fun σ hσ ↦ ?_⟩
      change insert ⟨v₀, hv₀⟩ σ ∈ (X.ripsComplex d).restrict (T : Set V)
      rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff]
      refine ⟨(Finset.insert_nonempty _ _).image _, fun a ha b hb ↦ ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have hda : X.dist v₀ a'.val < k := hball a'.val a'.property
      have hdb : X.dist v₀ b'.val < k := hball b'.val b'.property
      have htri := hconn.out.dist_triangle (u := a'.val) (v := v₀) (w := b'.val)
      rw [SimpleGraph.dist_comm (u := a'.val) (v := v₀)] at htri
      exact ⟨hconn.out a'.val b'.val, by omega⟩
    have hc : ContractibleSpace (AbstractSimplicialComplex.Realization
        ((X.ripsComplex d).restrict (T : Set V))) :=
      AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hcone
    obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp hc
    let ι := (AbstractSimplicialComplex.restrictInclusionOfSubset
      (X.ripsComplex d) hTS).realizationMap
    exact ⟨ι c, (ContinuousMap.Homotopic.refl ι).comp ⟨H⟩⟩
  · push Not at hball
    let R := T.sup (fun z ↦ X.dist v₀ z)
    obtain ⟨x, hxT, hxR⟩ := Finset.exists_mem_eq_sup T ⟨v₀, hv₀⟩ (fun z ↦ X.dist v₀ z)
    have hRx : X.dist v₀ x = R := hxR.symm
    have hkR : k ≤ R := by
      obtain ⟨z₀, hz₀, hkz⟩ := hball
      exact hkz.trans (Finset.le_sup (f := fun z ↦ X.dist v₀ z) hz₀)
    have hx_ne : x ≠ v₀ := fun h ↦ by subst h; simp at hRx; omega
    obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist v₀ x
    let x' := p.getVert (R - k)
    have hx'_dist : X.dist v₀ x' = R - k ∧ X.dist x' x = k := by
      have h := dist_getVert_eq hconn.out hp (i := R - k) (by omega)
      refine ⟨h.1, ?_⟩; rw [h.2, hp, hRx]; omega
    have hx'_mem : x' ∈ metricInterval X v₀ S := by
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := hTS hxT
      have h1 := hconn.out.dist_triangle (u := v₀) (v := x') (w := y₀)
      have h2 := hconn.out.dist_triangle (u := x') (v := x) (w := y₀)
      refine ⟨y₀, hy₀, by omega⟩
    let T' : Finset V := insert x' (T.erase x)
    have hv₀' : v₀ ∈ T' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne.symm, hv₀⟩)
    have hT'S : (T' : Set V) ⊆ metricInterval X v₀ S := fun z hz ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
      · exact hx'_mem
      · exact hTS (Finset.mem_of_mem_erase hz')
    have hsum_lt : (∑ z ∈ T', X.dist v₀ z) < ∑ z ∈ T, X.dist v₀ z := by
      have hle : ∑ z ∈ T', X.dist v₀ z ≤ X.dist v₀ x' + ∑ z ∈ T.erase x, X.dist v₀ z := by
        by_cases hx' : x' ∈ T.erase x
        · rw [show T' = T.erase x from Finset.insert_eq_of_mem hx']; exact Nat.le_add_left _ _
        · rw [Finset.sum_insert hx']
      have her : X.dist v₀ x + ∑ z ∈ T.erase x, X.dist v₀ z = ∑ z ∈ T, X.dist v₀ z :=
        Finset.add_sum_erase T (fun z ↦ X.dist v₀ z) hxT
      omega
    let f_val (y : (T : Set V)) : V := if y.val = x then x' else y.val
    have hf_mem : ∀ y : (T : Set V), f_val y ∈ T' := fun y ↦ by
      by_cases hy : y.val = x <;> simp [f_val, hy, T', Finset.mem_erase]
    have hxy_d : ∀ {σ : Finset (T : Set V)},
        σ ∈ (X.ripsComplex d).restrict (T : Set V) →
        ⟨x, hxT⟩ ∈ σ → ∀ z ∈ σ, X.dist x' z.val ≤ d := fun {σ} hσ hxσ z hz ↦ by
      rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff] at hσ
      have hzx : X.dist z.val x ≤ d :=
        (hσ.2 z.val (Finset.mem_image_of_mem _ hz) x (Finset.mem_image_of_mem _ hxσ)).2
      have hfp := hδ.dist_add_dist_le (WithGraphDist.ofVert x') (WithGraphDist.ofVert z.val)
        (WithGraphDist.ofVert v₀) (WithGraphDist.ofVert x)
      simp only [dist_withGraphDist, realDist_def] at hfp
      have hzv : X.dist v₀ z.val ≤ R := Finset.le_sup (f := fun w ↦ X.dist v₀ w) z.property
      have hk_le_R : ((R - k : ℕ) : ℝ) = (R : ℝ) - (k : ℝ) := Nat.cast_sub hkR
      rw [SimpleGraph.dist_comm (u := x') (v := v₀), hx'_dist.1, hx'_dist.2, hRx, hk_le_R,
        SimpleGraph.dist_comm (u := z.val) (v := v₀)] at hfp
      have hmax : (X.dist x' z.val : ℝ) + R - 2 * δ ≤
          max ((R : ℝ) - k + X.dist z.val x) (k + X.dist v₀ z.val) := sub_le_iff_le_add.mpr hfp
      have hreal : (X.dist x' z.val : ℝ) ≤ d := by
        rcases le_max_iff.mp hmax with h | h
        · linarith [show (X.dist z.val x : ℝ) ≤ d from mod_cast hzx]
        · have hk2 : (2 * k : ℝ) ≤ d := mod_cast hd
          linarith [show (X.dist v₀ z.val : ℝ) ≤ R from mod_cast hzv]
      exact Nat.cast_le.mp hreal
    have hstep : ∀ {σ : Finset (T : Set V)},
        σ ∈ (X.ripsComplex d).restrict (T : Set V) →
        ∀ u ∈ σ, ∀ w ∈ σ,
          X.dist u.val (f_val w) ≤ d ∧ X.dist (f_val u) (f_val w) ≤ d := fun {σ} hσ u hu w hw ↦ by
      have hσ_mem : σ ∈ (X.ripsComplex d).restrict (T : Set V) := hσ
      rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff] at hσ
      have hpair : ∀ a ∈ σ, ∀ b ∈ σ, X.dist a.val b.val ≤ d := fun a ha b hb ↦
        (hσ.2 a.val (Finset.mem_image_of_mem _ ha) b.val (Finset.mem_image_of_mem _ hb)).2
      by_cases hxσ : ⟨x, hxT⟩ ∈ σ
      · by_cases hux : u.val = x <;> by_cases hwx : w.val = x <;>
          simp only [f_val, hux, ↓reduceIte, hwx]
        · refine ⟨by rw [SimpleGraph.dist_comm (u := x) (v := x')]
                     exact hux ▸ hxy_d hσ_mem hxσ u hu, by simp⟩
        · exact ⟨by simpa [hux] using hpair u hu w hw, hxy_d hσ_mem hxσ w hw⟩
        · exact ⟨by rw [SimpleGraph.dist_comm (u := u.val) (v := x')]; exact hxy_d hσ_mem hxσ u hu,
            by rw [SimpleGraph.dist_comm (u := u.val) (v := x')]; exact hxy_d hσ_mem hxσ u hu⟩
        · exact ⟨hpair u hu w hw, hpair u hu w hw⟩
      · have hune : u.val ≠ x := fun h ↦ hxσ ((Subtype.ext h : u = ⟨x, hxT⟩) ▸ hu)
        have hwne : w.val ≠ x := fun h ↦ hxσ ((Subtype.ext h : w = ⟨x, hxT⟩) ▸ hw)
        simp only [f_val, hune, ↓reduceIte, hwne]
        exact ⟨hpair u hu w hw, hpair u hu w hw⟩
    let f : PreAbstractSimplicialComplex.SimplicialMap
        ((X.ripsComplex d).restrict (T : Set V)).toPreAbstractSimplicialComplex
        ((X.ripsComplex d).restrict (T' : Set V)).toPreAbstractSimplicialComplex :=
      { toFun := fun y ↦ ⟨f_val y, hf_mem y⟩
        map_face' := fun σ hσ ↦ by
          change σ ∈ (X.ripsComplex d).restrict (T : Set V) at hσ
          change σ.image (fun y ↦ ⟨f_val y, hf_mem y⟩) ∈ (X.ripsComplex d).restrict (T' : Set V)
          have hσne := ((X.ripsComplex d).restrict (T : Set V)).isRelLowerSet_faces hσ |>.1
          rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff]
          refine ⟨Finset.Nonempty.image (Finset.Nonempty.image hσne _) _, fun a ha b hb ↦ ?_⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
          exact ⟨hconn.out _ _, (hstep hσ y' hy' z' hz').2⟩ }
    let ιT := AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d) hTS
    let ιT' := AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d) hT'S
    have hcontig : PreAbstractSimplicialComplex.AreContiguous ιT (ιT'.comp f) := by
      intro σ hσ
      change σ ∈ (X.ripsComplex d).restrict (T : Set V) at hσ
      change (σ.image ιT ∪ σ.image (ιT'.comp f)) ∈
        (X.ripsComplex d).restrict (metricInterval X v₀ S)
      have hσne := ((X.ripsComplex d).restrict (T : Set V)).isRelLowerSet_faces hσ |>.1
      rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff]
      refine ⟨Finset.Nonempty.image (Finset.Nonempty.inl (Finset.Nonempty.image hσne _)) _,
        fun a ha b hb ↦ ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      refine ⟨hconn.out _ _, ?_⟩
      have mem_cases : ∀ u ∈ σ.image ιT ∪ σ.image (ιT'.comp f),
          ∃ y ∈ σ, u.val = y.val ∨ u.val = f_val y := fun u hu ↦ by
        rcases Finset.mem_union.mp hu with hu | hu <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
        · exact ⟨y, hy, Or.inl (by
            dsimp only [ιT]; rw [AbstractSimplicialComplex.coe_restrictInclusionOfSubset])⟩
        · exact ⟨y, hy, Or.inr (by
            dsimp only [ιT', f]
            rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
              AbstractSimplicialComplex.coe_restrictInclusionOfSubset]; rfl)⟩
      obtain ⟨y, hy, hyu⟩ := mem_cases a' ha'
      obtain ⟨z, hz, hzv⟩ := mem_cases b' hb'
      rcases hyu with hyu | hyu <;> rcases hzv with hzv | hzv <;> rw [hyu, hzv]
      · rw [AbstractSimplicialComplex.mem_restrict_iff, mem_ripsComplex_iff] at hσ
        exact (hσ.2 y.val (Finset.mem_image_of_mem _ hy) z.val (Finset.mem_image_of_mem _ hz)).2
      · exact (hstep hσ y hy z hz).1
      · rw [SimpleGraph.dist_comm (u := f_val y) (v := z.val)]; exact (hstep hσ z hz y hy).1
      · exact (hstep hσ y hy z hz).2
    have hhom : ιT.realizationMap.Homotopic (ιT'.realizationMap.comp f.realizationMap) := by
      simpa [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] using
        hcontig.homotopic_realizationMap
    obtain ⟨c, hc⟩ := ih (∑ z ∈ T', X.dist v₀ z) (by omega) T' hv₀' hT'S le_rfl
    exact ⟨c, hhom.trans (hc.comp (ContinuousMap.Homotopic.refl _))⟩

/-- In a connected `δ`-hyperbolic graph, for `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`, the simplicial inclusion of
every finite vertex set `S` into the metric interval `metricInterval X v₀ S` is nullhomotopic on
realizations of `X.ripsComplex d`. -/
theorem exists_nullhomotopic_restrict_metricInterval (X : SimpleGraph V)
    [Fact X.Connected] {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (v₀ : V)
    (S : Finset V) (hS : S.Nonempty) {d : ℕ} (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) :
    (AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d)
      (subset_metricInterval_self (X := X) v₀ S)).realizationMap.Nullhomotopic := by
  let T := insert v₀ S
  have hTS : (T : Set V) ⊆ metricInterval X v₀ S := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzS
    · exact mem_metricInterval_self hS
    · exact subset_metricInterval_self v₀ S hzS
  have hST : (S : Set V) ⊆ (T : Set V) :=
    fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)
  have hcomp : AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d)
      (subset_metricInterval_self (X := X) v₀ S) =
      (AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d) hTS).comp
        (AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d) hST) :=
    DFunLike.ext _ _ fun _ ↦ Subtype.ext (by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        AbstractSimplicialComplex.coe_restrictInclusionOfSubset,
        AbstractSimplicialComplex.coe_restrictInclusionOfSubset,
        AbstractSimplicialComplex.coe_restrictInclusionOfSubset])
  obtain ⟨c, hc⟩ := nullhomotopic_restrict_metricInterval_aux X hδ v₀ S hd
    (∑ z ∈ T, X.dist v₀ z) T (Finset.mem_insert_self _ _) hTS le_rfl
  rw [hcomp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  exact ⟨c, hc.comp (ContinuousMap.Homotopic.refl _)⟩

end MetricIntervalNullhomotopy

/-- Every continuous map from a compact space into `(X.ripsComplex d).Realization` is nullhomotopic
when `X` is connected and `δ`-hyperbolic and `d ≥ 2 * (⌊2 * δ⌋₊ + 1)`. -/
theorem nullhomotopic_of_isCompact_ripsComplex (X : SimpleGraph V) [Fact X.Connected] [Nonempty V]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : 2 * (⌊2 * δ⌋₊ + 1) ≤ d) {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y, AbstractSimplicialComplex.Realization (X.ripsComplex d))) : f.Nullhomotopic := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hne
  · let c := AbstractSimplicialComplex.vertex (X.ripsComplex d) (Classical.arbitrary V)
    refine ⟨c, ⟨⟨⟨fun p ↦ (hY.false p.2).elim,
      continuous_iff_continuousAt.mpr fun p ↦ (hY.false p.2).elim⟩,
      fun y ↦ (hY.false y).elim, fun y ↦ (hY.false y).elim⟩⟩⟩
  · obtain ⟨y₀⟩ := hne
    obtain ⟨S, g, hg⟩ := (X.ripsComplex d).exists_finite_restrict_factorization f
      (isCompact_range f.continuous)
    obtain ⟨v₀, _⟩ := ((X.ripsComplex d).restrict (S : Set V)).isRelLowerSet_faces
      (AbstractSimplicialComplex.support_mem _ (g y₀)) |>.1
    have hS : S.Nonempty := ⟨v₀.val, v₀.property⟩
    obtain ⟨c, hc⟩ := exists_nullhomotopic_restrict_metricInterval X hδ v₀.val S hS hd
    let ιM :=
      AbstractSimplicialComplex.restrictInclusion (X.ripsComplex d) (metricInterval X v₀.val S)
    have hmap : (X.ripsComplex d).restrictInclusion (S : Set V) =
        ιM.comp (AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d)
          (subset_metricInterval_self (X := X) v₀.val S)) :=
      (AbstractSimplicialComplex.restrictInclusion_comp_restrictInclusionOfSubset _ _).symm
    have hfac : f = ιM.realizationMap.comp
        ((AbstractSimplicialComplex.restrictInclusionOfSubset (X.ripsComplex d)
          (subset_metricInterval_self (X := X) v₀.val S)).realizationMap.comp g) := by
      rw [← hg, hmap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
        ContinuousMap.comp_assoc]
    rw [hfac]
    exact ⟨ιM.realizationMap c, (ContinuousMap.Homotopic.refl ιM.realizationMap).comp
      (hc.comp (ContinuousMap.Homotopic.refl g))⟩

/-- standard Lean axioms Rips complex contractibility: in a nonempty connected `δ`-hyperbolic
graph `X`,
there exists `d₀ : ℕ` such that `(X.ripsComplex d).Realization` is `(m - 1)`-connected for all
`d ≥ d₀` and all `m : ℕ`. -/
theorem isConnBelow_ripsComplex (X : SimpleGraph V) [Fact X.Connected] [Nonempty V] {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ m : ℕ,
      TopologicalSpace.IsConnBelow m (AbstractSimplicialComplex.Realization (X.ripsComplex d)) := by
  refine ⟨2 * (⌊2 * δ⌋₊ + 1), fun d hd m ↦ ?_⟩
  have : Nonempty (AbstractSimplicialComplex.Realization (X.ripsComplex d)) :=
    ⟨AbstractSimplicialComplex.vertex (X.ripsComplex d) (Classical.arbitrary V)⟩
  refine TopologicalSpace.isConnBelow_of_forall_nullhomotopic_inclusion (fun s hs ↦ ?_) m
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  exact nullhomotopic_of_isCompact_ripsComplex X hδ hd ⟨Subtype.val, continuous_subtypeVal⟩

end RipsComplex

end SimpleGraph
