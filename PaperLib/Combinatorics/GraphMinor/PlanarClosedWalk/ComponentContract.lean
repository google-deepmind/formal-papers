module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarContract
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarWhitney

/-!
# Component Contraction and Finite 2-Connected Exhaustion

This module provides the finite-approximation machinery for locally finite 3-connected graphs:

1. **Component contraction (`componentContract`)**: contracting each connected component of
   `G - B` to a single vertex yields a finite 3-vertex-connected minor of `G` whenever `B` is
   finite, `4 ≤ B.encard`, and `G[B]` is 2-vertex-connected.
2. **2-connected finite exhaustion (`exists_finite_twoConnected_superset`)**: by iterative ear
   addition, every finite vertex subset in a 3-vertex-connected graph extends to a finite
   2-vertex-connected subset of cardinality `≥ 4`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Component Contraction `componentContract` -/

section ComponentContraction

/-- Vertices of the component contraction of `G` outside `B`: elements of `B` together with
connected components of `G - B`. -/
abbrev CompContractV (G : SimpleGraph V) (B : Set V) :=
  B ⊕ (G.induce Bᶜ).ConnectedComponent

/-- The branch set in `V` represented by each vertex of `CompContractV G B`. -/
def compBranch (G : SimpleGraph V) (B : Set V) : CompContractV G B → Set V
  | .inl x => {x.val}
  | .inr C => {v : V | ∃ hv : v ∉ B, (G.induce Bᶜ).connectedComponentMk ⟨v, hv⟩ = C}

@[simp] lemma compBranch_inl (G : SimpleGraph V) (B : Set V) (x : B) :
    compBranch G B (.inl x) = {x.val} := rfl

@[simp] lemma compBranch_inr (G : SimpleGraph V) (B : Set V)
    (C : (G.induce Bᶜ).ConnectedComponent) :
    compBranch G B (.inr C) =
      {v : V | ∃ hv : v ∉ B, (G.induce Bᶜ).connectedComponentMk ⟨v, hv⟩ = C} := rfl

/-- Quotient projection `V → CompContractV G B`. -/
noncomputable def compProj (G : SimpleGraph V) (B : Set V) (v : V) : CompContractV G B := by
  classical
  exact if hv : v ∈ B then .inl ⟨v, hv⟩
    else .inr ((G.induce Bᶜ).connectedComponentMk ⟨v, hv⟩)

@[simp] lemma compProj_of_mem {G : SimpleGraph V} {B : Set V} {v : V} (hv : v ∈ B) :
    compProj G B v = .inl ⟨v, hv⟩ := by
  classical
  simp only [compProj, hv, ↓reduceDIte]

@[simp] lemma compProj_of_not_mem {G : SimpleGraph V} {B : Set V} {v : V} (hv : v ∉ B) :
    compProj G B v = .inr ((G.induce Bᶜ).connectedComponentMk ⟨v, hv⟩) := by
  classical
  simp only [compProj, hv, ↓reduceDIte]

lemma mem_compBranch_iff_compProj_eq {G : SimpleGraph V} {B : Set V} {v : V}
    {p : CompContractV G B} :
    v ∈ compBranch G B p ↔ compProj G B v = p := by
  cases p with
  | inl x =>
    simp only [compBranch, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact compProj_of_mem x.property
    · intro h
      by_cases hv : v ∈ B
      · rw [compProj_of_mem hv] at h
        exact congrArg Subtype.val (Sum.inl.inj h)
      · rw [compProj_of_not_mem hv] at h
        exact absurd h (by simp)
  | inr C =>
    simp only [compBranch, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hC⟩; rw [compProj_of_not_mem hv, hC]
    · intro h
      by_cases hv : v ∈ B
      · rw [compProj_of_mem hv] at h; exact absurd h (by simp)
      · rw [compProj_of_not_mem hv] at h; exact ⟨hv, Sum.inr.inj h⟩

lemma compBranch_nonempty (G : SimpleGraph V) (B : Set V) (p : CompContractV G B) :
    (compBranch G B p).Nonempty := by
  cases p with
  | inl x => exact ⟨x.val, rfl⟩
  | inr C =>
    obtain ⟨u, hu⟩ := C.exists_rep
    exact ⟨u.val, u.property, hu⟩

lemma compBranch_connected (G : SimpleGraph V) (B : Set V) (p : CompContractV G B) :
    (G.induce (compBranch G B p)).Connected := by
  cases p with
  | inl x =>
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨x.val, rfl⟩⟩ }
    have ha : a.val = x.val := a.property
    have hb : b.val = x.val := b.property
    have : a = b := Subtype.ext (ha.trans hb.symm)
    rw [this]
  | inr C =>
    obtain ⟨u₀, hu₀⟩ := C.exists_rep
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u₀.val, u₀.property, hu₀⟩⟩ }
    obtain ⟨haB, haC⟩ := a.property
    obtain ⟨hbB, hbC⟩ := b.property
    obtain ⟨q⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
    have hlift : ∀ {x y : (Bᶜ : Set V)} (r : (G.induce Bᶜ).Walk x y),
        (G.induce Bᶜ).connectedComponentMk x = C →
        ∃ (hx : x.val ∈ compBranch G B (.inr C)) (hy : y.val ∈ compBranch G B (.inr C)),
          (G.induce (compBranch G B (.inr C))).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
      intro x y r
      induction r with
      | @nil u =>
        intro hxC
        have hx : u.val ∈ compBranch G B (.inr C) := ⟨u.property, hxC⟩
        exact ⟨hx, hx, Reachable.rfl⟩
      | @cons x y z hxy r ih =>
        intro hxC
        have hyC : (G.induce Bᶜ).connectedComponentMk y = C :=
          (ConnectedComponent.sound hxy.symm.reachable).trans hxC
        obtain ⟨hy_mem, hz_mem, hr⟩ := ih hyC
        have hx_mem : x.val ∈ compBranch G B (.inr C) := ⟨x.property, hxC⟩
        have hadj : (G.induce (compBranch G B (.inr C))).Adj ⟨x.val, hx_mem⟩ ⟨y.val, hy_mem⟩ := hxy
        exact ⟨hx_mem, hz_mem, hadj.reachable.trans hr⟩
    obtain ⟨_, _, hreach⟩ := hlift q haC
    exact hreach

lemma compBranch_pairwise_disjoint (G : SimpleGraph V) (B : Set V) :
    Pairwise (fun p q : CompContractV G B ↦ Disjoint (compBranch G B p) (compBranch G B q)) := by
  intro p q hne
  rw [Set.disjoint_left]
  intro v hp hq
  rw [mem_compBranch_iff_compProj_eq] at hp hq
  exact hne (hp.symm.trans hq)

/-- The component contraction graph of `G` outside `B`: vertices in `B` stay individual, while
each connected component of `G - B` is contracted to a single vertex. -/
def componentContract (G : SimpleGraph V) (B : Set V) : SimpleGraph (CompContractV G B) where
  Adj p q := p ≠ q ∧ ∃ u ∈ compBranch G B p, ∃ v ∈ compBranch G B q, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma componentContract_adj_inl_inl {G : SimpleGraph V} {B : Set V} (x y : B) :
    (componentContract G B).Adj (.inl x) (.inl y) ↔ G.Adj x.val y.val := by
  constructor
  · rintro ⟨_, u, hu, v, hv, hadj⟩
    have hux : u = x.val := hu
    have hvy : v = y.val := hv
    rwa [← hux, ← hvy]
  · intro hadj
    exact ⟨fun h ↦ hadj.ne (congrArg Subtype.val (Sum.inl.inj h)), x.val, rfl, y.val, rfl, hadj⟩

lemma componentContract_not_adj_inr_inr {G : SimpleGraph V} {B : Set V}
    (C₁ C₂ : (G.induce Bᶜ).ConnectedComponent) :
    ¬ (componentContract G B).Adj (.inr C₁) (.inr C₂) := by
  rintro ⟨hne, u, ⟨huB, huC⟩, v, ⟨hvB, hvC⟩, hadj⟩
  have hsound : (G.induce Bᶜ).connectedComponentMk ⟨u, huB⟩ =
      (G.induce Bᶜ).connectedComponentMk ⟨v, hvB⟩ :=
    ConnectedComponent.sound (Adj.reachable hadj)
  exact hne (congrArg Sum.inr (huC.symm.trans (hsound.trans hvC)))

/-- `componentContract G B` is a minor of `G`. -/
theorem isMinor_componentContract (G : SimpleGraph V) (B : Set V) :
    IsMinor (componentContract G B) G :=
  (isMinor_iff _ _).mpr ⟨compBranch G B, compBranch_nonempty G B, compBranch_connected G B,
    compBranch_pairwise_disjoint G B, fun _ _ h ↦ h.2⟩

/-- Helper: extracting a boundary vertex in the same component of `G - B` from a walk hitting `B`
for the first time at its endpoint. -/
private lemma exists_boundary_of_first_hit {G : SimpleGraph V} {B : Set V}
    {x y : V} (r : G.Walk x y) (hx : x ∉ B) (hy : y ∈ B)
    (hdl : ∀ z ∈ r.support.dropLast, z ∉ B) :
    ∃ (w : (Bᶜ : Set V)), (G.induce Bᶜ).connectedComponentMk w =
      (G.induce Bᶜ).connectedComponentMk ⟨x, hx⟩ ∧ G.Adj w.val y := by
  induction r with
  | nil => exact (hx hy).elim
  | @cons a c d hac s ih =>
    by_cases hc : c ∈ B
    · have hcd : c = d := by
        cases s with
        | nil => rfl
        | cons hce t =>
          exfalso
          have hc_mem : c ∈ (Walk.cons hac (Walk.cons hce t)).support.dropLast := by
            rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _),
              Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          exact hdl c hc_mem hc
      subst hcd
      exact ⟨⟨a, hx⟩, rfl, hac⟩
    · have hdl' : ∀ z ∈ s.support.dropLast, z ∉ B := fun z hz ↦
        hdl z (by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil s)]
          exact List.mem_cons_of_mem _ hz)
      obtain ⟨w, hwC, hwd⟩ := ih hc hy hdl'
      have hac' : (G.induce Bᶜ).Adj ⟨a, hx⟩ ⟨c, hc⟩ := hac
      exact ⟨w, hwC.trans (ConnectedComponent.sound hac'.symm.reachable), hwd⟩

/-- In a connected graph `G`, every connected component of `G - B` (for nonempty `B`) has a vertex
adjacent to `B`. -/
lemma exists_adj_of_componentCompl {G : SimpleGraph V} (hconn : G.Connected)
    {B : Set V} (hBne : B.Nonempty) (C : (G.induce Bᶜ).ConnectedComponent) :
    ∃ (w : (Bᶜ : Set V)) (b : B),
      (G.induce Bᶜ).connectedComponentMk w = C ∧ G.Adj w.val b.val := by
  obtain ⟨u, huC⟩ := C.exists_rep
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨p⟩ := hconn u.val b₀
  obtain ⟨b, q, hbB, hdrop, _⟩ := exists_first_hit_walk p hb₀
  obtain ⟨w, hwC, hwb⟩ := exists_boundary_of_first_hit q u.property hbB hdrop
  exact ⟨w, ⟨b, hbB⟩, hwC.trans huC, hwb⟩

/-- When `G` is locally finite and connected and `B` is finite and nonempty, `CompContractV G B`
is finite. -/
theorem finite_compContractV {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {B : Set V} (hBfin : B.Finite) (hBne : B.Nonempty) :
    Finite (CompContractV G B) := by
  classical
  have _ : Finite B := hBfin.to_subtype
  let N : Set V := ⋃ b ∈ B, G.neighborSet b
  have hNfin : N.Finite :=
    hBfin.biUnion fun b _ ↦ G.coe_neighborFinset b ▸ (G.neighborFinset b).finite_toSet
  have _ : Finite N := hNfin.to_subtype
  have hfinC : Finite (G.induce Bᶜ).ConnectedComponent := by
    let rep : (G.induce Bᶜ).ConnectedComponent → N := fun C ↦
      let h := exists_adj_of_componentCompl hconn hBne C
      ⟨h.choose.val, Set.mem_biUnion h.choose_spec.choose.property h.choose_spec.choose_spec.2.symm⟩
    refine Finite.of_injective rep fun C₁ C₂ heq ↦ ?_
    have h1 := (exists_adj_of_componentCompl hconn hBne C₁).choose_spec.choose_spec.1
    have h2 := (exists_adj_of_componentCompl hconn hBne C₂).choose_spec.choose_spec.1
    have hval : (exists_adj_of_componentCompl hconn hBne C₁).choose =
        (exists_adj_of_componentCompl hconn hBne C₂).choose :=
      Subtype.ext (congrArg (Subtype.val : N → V) heq)
    rw [← h1, ← h2, hval]
  exact inferInstance

/-- Projecting a `G`-walk avoiding `S` via `compProj G B` yields reachability in
`(componentContract G B).induce Sᶜ`. -/
private lemma reachable_componentContract_of_walk {G : SimpleGraph V} {B : Set V}
    {S : Set (CompContractV G B)} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, compProj G B z ∉ S) :
    ((componentContract G B).induce Sᶜ).Reachable
      ⟨compProj G B u, hp u (Walk.start_mem_support p)⟩
      ⟨compProj G B v, hp v (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab q ih =>
    have ha : compProj G B a ∉ S := hp a (Walk.start_mem_support _)
    have hq : ∀ z ∈ q.support, compProj G B z ∉ S := fun z hz ↦
      hp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
    have hih := ih hq
    by_cases heq : compProj G B a = compProj G B b
    · have hsub : (⟨compProj G B a, ha⟩ : (Sᶜ : Set _)) =
          ⟨compProj G B b, hq b (Walk.start_mem_support q)⟩ := Subtype.ext heq
      rwa [hsub]
    · have hadj : ((componentContract G B).induce Sᶜ).Adj
          ⟨compProj G B a, ha⟩ ⟨compProj G B b, hq b (Walk.start_mem_support q)⟩ :=
        ⟨heq, a, mem_compBranch_iff_compProj_eq.mpr rfl,
          b, mem_compBranch_iff_compProj_eq.mpr rfl, hab⟩
      exact hadj.reachable.trans hih

/-- **3-Connectedness of Component Contraction**: if `G` is 3-vertex-connected and `B` has at least
4 vertices with `G[B]` 2-vertex-connected, then `componentContract G B` is 3-vertex-connected. -/
theorem isVertexConnected_three_componentContract {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B : Set V} (hB4 : 4 ≤ B.encard)
    (hB2 : (G.induce B).IsVertexConnected 2) :
    (componentContract G B).IsVertexConnected 3 := by
  classical
  have hinj : Function.Injective (Sum.inl : B → CompContractV G B) := Sum.inl_injective
  have hcard4 : (4 : ENat) ≤ ENat.card (CompContractV G B) := by
    calc (4 : ENat) ≤ B.encard := hB4
      _ = ENat.card B := (ENat.card_coe_set_eq B).symm
      _ ≤ ENat.card (CompContractV G B) := ENat.card_le_card_of_injective hinj
  rw [isVertexConnected_iff]
  refine ⟨hcard4, fun {S} hS p q ↦ ?_⟩
  by_cases hcomp : ∃ C : (G.induce Bᶜ).ConnectedComponent, Sum.inr C ∈ S
  · -- Case B: `S` contains at least one contracted component, so `S ∩ inl(B)` has size ≤ 1.
    obtain ⟨C₀, hC₀S⟩ := hcomp
    let SB : Set B := {b : B | Sum.inl b ∈ S}
    have hSB_lt : SB.encard < 2 := by
      have hsub : insert (Sum.inr C₀) (Sum.inl '' SB) ⊆ S := by
        rintro x (rfl | ⟨b, hb, rfl⟩)
        · exact hC₀S
        · exact hb
      have hnotmem : Sum.inr C₀ ∉ Sum.inl '' SB := by rintro ⟨_, _, h⟩; exact absurd h (by simp)
      have hle : SB.encard + 1 ≤ S.encard := by
        calc SB.encard + 1 = (Sum.inl '' SB).encard + 1 := by
              rw [Function.Injective.encard_image Sum.inl_injective]
          _ = (insert (Sum.inr C₀) (Sum.inl '' SB)).encard :=
              (Set.encard_insert_of_notMem hnotmem).symm
          _ ≤ S.encard := Set.encard_le_encard hsub
      have hfinS : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top 3))
      obtain ⟨n, hn⟩ := hfinS.exists_encard_eq_coe
      have hfinSB : SB.Finite :=
        Set.encard_lt_top_iff.mp (lt_of_le_of_lt (le_trans le_self_add hle)
          (hS.trans (ENat.natCast_lt_top 3)))
      obtain ⟨m, hm⟩ := hfinSB.exists_encard_eq_coe
      rw [hm] at hle ⊢
      rw [hn] at hle hS
      norm_cast at hle hS ⊢
      omega
    have hBconn : ((G.induce B).induce SBᶜ).Preconnected := (isVertexConnected_iff.mp hB2).2 hSB_lt
    have hSB_ne_compl : (SBᶜ : Set B).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      rw [hempty, Set.encard_univ, ENat.card_coe_set_eq] at hSB_lt
      exact not_lt_of_ge hB4 (lt_trans hSB_lt (by decide))
    -- Any two vertices of `B \ SB` are reachable in `(componentContract G B).induce Sᶜ`.
    have hreach_B : ∀ (b₁ b₂ : B) (hb₁ : Sum.inl b₁ ∉ S) (hb₂ : Sum.inl b₂ ∉ S),
        ((componentContract G B).induce Sᶜ).Reachable ⟨.inl b₁, hb₁⟩ ⟨.inl b₂, hb₂⟩ := by
      intro b₁ b₂ hb₁ hb₂
      obtain ⟨w⟩ := hBconn ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      let f : ((G.induce B).induce SBᶜ) →g ((componentContract G B).induce Sᶜ) :=
        { toFun := fun x ↦ ⟨.inl x.val, x.property⟩
          map_rel' := fun hadj ↦ (componentContract_adj_inl_inl _ _).mpr hadj }
      exact (w.map f).reachable
    -- Every vertex `r ∉ S` reaches some `inl b ∉ S` in `(componentContract G B).induce Sᶜ`.
    have hreach_to_B : ∀ r : (Sᶜ : Set (CompContractV G B)),
        ∃ (b : B) (hb : Sum.inl b ∉ S),
          ((componentContract G B).induce Sᶜ).Reachable r ⟨.inl b, hb⟩ := by
      rintro ⟨b | C, hr_mem⟩
      · exact ⟨b, hr_mem, Reachable.rfl⟩
      · obtain ⟨b₀⟩ := hSB_ne_compl.to_subtype
        obtain ⟨u, huC⟩ := C.exists_rep
        let SV : Set V := Subtype.val '' SB
        have hSV_lt : SV.encard < 3 := by
          calc SV.encard ≤ SB.encard := Set.encard_image_le _ _
            _ < 2 := hSB_lt
            _ < 3 := by decide
        have huSV : u.val ∉ SV := by
          rintro ⟨b, _, hbu⟩; exact u.property (hbu ▸ b.property)
        have hb₀SV : b₀.val.val ∉ SV := by
          rintro ⟨b, hb, hbb⟩
          have : b = b₀.val := Subtype.ext hbb
          exact b₀.property (this ▸ hb)
        obtain ⟨w, hw⟩ := isVertexReachable_iff_exists_walk.mp
          ((isVertexConnected_def.mp h3).2 u.val b₀.val.val) hSV_lt huSV hb₀SV
        obtain ⟨b₁, q, hb₁B, hdrop, hqsub⟩ := exists_first_hit_walk w b₀.val.property
        obtain ⟨z, hzC, hzb₁⟩ := exists_boundary_of_first_hit q u.property hb₁B hdrop
        have hb₁S : Sum.inl (⟨b₁, hb₁B⟩ : B) ∉ S := by
          intro hmem
          have hmemSV : b₁ ∈ SV := ⟨⟨b₁, hb₁B⟩, hmem, rfl⟩
          exact hw b₁ (hqsub b₁ (Walk.end_mem_support q)) hmemSV
        refine ⟨⟨b₁, hb₁B⟩, hb₁S, ?_⟩
        have hadj : ((componentContract G B).induce Sᶜ).Adj
            ⟨.inr C, hr_mem⟩ ⟨.inl ⟨b₁, hb₁B⟩, hb₁S⟩ :=
          ⟨by simp, z.val, ⟨z.property, hzC.trans huC⟩, b₁, rfl, hzb₁⟩
        exact hadj.reachable
    obtain ⟨b₁, hb₁, hr₁⟩ := hreach_to_B p
    obtain ⟨b₂, hb₂, hr₂⟩ := hreach_to_B q
    exact hr₁.trans ((hreach_B b₁ b₂ hb₁ hb₂).trans hr₂.symm)
  · -- Case A: `S` contains no contracted component, so `S ⊆ inl(B)`.
    push Not at hcomp
    let SV : Set V := {v : V | ∃ hv : v ∈ B, Sum.inl ⟨v, hv⟩ ∈ S}
    have hSV_le : SV.encard ≤ S.encard := by
      let f : SV → S := fun x ↦ ⟨.inl ⟨x.val, x.property.1⟩, x.property.2⟩
      have hf : Function.Injective f := fun x y h ↦ by
        have h1 : (Sum.inl ⟨x.val, x.property.1⟩ : CompContractV G B) =
            Sum.inl ⟨y.val, y.property.1⟩ :=
          congrArg Subtype.val h
        exact Subtype.ext (congrArg (Subtype.val : B → V) (Sum.inl.inj h1))
      rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
      exact ENat.card_le_card_of_injective hf
    have hSV_lt : SV.encard < 3 := lt_of_le_of_lt hSV_le hS
    obtain ⟨u, hu⟩ := compBranch_nonempty G B p.val
    obtain ⟨v, hv⟩ := compBranch_nonempty G B q.val
    have hu_proj : compProj G B u = p.val := mem_compBranch_iff_compProj_eq.mp hu
    have hv_proj : compProj G B v = q.val := mem_compBranch_iff_compProj_eq.mp hv
    have huSV : u ∉ SV := by
      rintro ⟨huB, huS⟩
      exact p.property (hu_proj ▸ (compProj_of_mem huB).symm ▸ huS)
    have hvSV : v ∉ SV := by
      rintro ⟨hvB, hvS⟩
      exact q.property (hv_proj ▸ (compProj_of_mem hvB).symm ▸ hvS)
    obtain ⟨w, hw⟩ := isVertexReachable_iff_exists_walk.mp
      ((isVertexConnected_def.mp h3).2 u v) hSV_lt huSV hvSV
    have hproj_not : ∀ z ∈ w.support, compProj G B z ∉ S := by
      intro z hz hmem
      by_cases hzB : z ∈ B
      · rw [compProj_of_mem hzB] at hmem
        exact hw z hz ⟨hzB, hmem⟩
      · rw [compProj_of_not_mem hzB] at hmem
        exact hcomp _ hmem
    have hreach := reachable_componentContract_of_walk w hproj_not
    have hp_eq : (⟨compProj G B u, hproj_not u (Walk.start_mem_support w)⟩ :
        (Sᶜ : Set _)) = p := Subtype.ext hu_proj
    have hq_eq : (⟨compProj G B v, hproj_not v (Walk.end_mem_support w)⟩ :
        (Sᶜ : Set _)) = q := Subtype.ext hv_proj
    rwa [hp_eq, hq_eq] at hreach

end ComponentContraction

/-! ### 2. Finite 2-Connected Exhaustion by Ear Addition -/

section TwoConnectedExhaustion

private lemma walk_support_eq_dropLast_append {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = p.support.dropLast ++ [v] := by
  have h := List.dropLast_append_getLast (Walk.support_ne_nil p)
  rw [Walk.getLast_support] at h
  exact h.symm

/-- In any 3-vertex-connected graph (finite or infinite), every vertex `u` has a neighbor distinct
from any two given vertices `a, b`. -/
lemma IsVertexConnected.exists_adj_ne_two_gen {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (u a b : V) :
    ∃ w : V, w ≠ a ∧ w ≠ b ∧ G.Adj u w := by
  classical
  have hcard4 : (4 : ENat) ≤ ENat.card V := (isVertexConnected_iff.mp h3).1
  have hex : ∃ x : V, x ≠ u ∧ x ≠ a ∧ x ≠ b := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set V) ⊆ ({u, a, b} : Set V) := fun x _ ↦ by
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = a
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hall x h1 h2))
    have hle : ENat.card V ≤ ({u, a, b} : Set V).encard := by
      rw [← Set.encard_univ]; exact Set.encard_le_encard hsub
    have h3le : ({u, a, b} : Set V).encard ≤ 3 := by
      calc ({u, a, b} : Set V).encard ≤ ({a, b} : Set V).encard + 1 := Set.encard_insert_le _ _
        _ ≤ ({b} : Set V).encard + 1 + 1 := by gcongr; exact Set.encard_insert_le _ _
        _ = 3 := by rw [Set.encard_singleton]; decide
    exact not_lt_of_ge (le_trans hcard4 hle) (lt_of_le_of_lt h3le (by decide))
  obtain ⟨x, hxu, hxa, hxb⟩ := hex
  have hS_lt : ({a, b} : Set V).encard < 3 := by
    have hle : ({a, b} : Set V).encard ≤ 2 := by
      calc ({a, b} : Set V).encard ≤ ({b} : Set V).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; decide
    exact lt_of_le_of_lt hle (by decide)
  by_cases huab : u ∈ ({a, b} : Set V)
  · have hS' : (({a, b} : Set V) \ {u}).encard < 3 :=
      lt_of_le_of_lt (Set.encard_le_encard Set.sdiff_subset) hS_lt
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h3).2 u x)
      hS' (fun h ↦ h.2 rfl)
      (fun h ↦ by rcases h.1 with rfl | rfl <;> [exact hxa rfl; exact hxb rfl])
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ =>
      have hw : w ∉ ({a, b} : Set V) \ {u} := hp w (by simp [Walk.start_mem_support])
      exact ⟨w, fun hwa ↦ hw ⟨Or.inl hwa, huw.ne'⟩,
        fun hwb ↦ hw ⟨Or.inr hwb, huw.ne'⟩, huw⟩
  · obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h3).2 u x)
      hS_lt huab (by rintro (rfl | rfl) <;> [exact hxa rfl; exact hxb rfl])
    cases p with
    | nil => exact (hxu rfl).elim
    | @cons _ w _ huw _ =>
      have hw : w ∉ ({a, b} : Set V) := hp w (by simp [Walk.start_mem_support])
      exact ⟨w, fun h ↦ hw (Or.inl h), fun h ↦ hw (Or.inr h), huw⟩

/-- In a 3-connected graph (finite or infinite), `R.rot (R.rot d) ≠ d` for every dart `d`. -/
lemma RotationScheme.rot_rot_ne_self_of_threeConnected_gen {G : SimpleGraph V}
    (R : G.RotationScheme) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    R.rot (R.rot d) ≠ d := by
  intro hfix
  obtain ⟨w, hw1, hw2, hadj⟩ := h3.exists_adj_ne_two_gen d.fst d.snd (R.rot d).snd
  let d' : G.Dart := ⟨(d.fst, w), hadj⟩
  have hsc := R.sameCycle_of_fst_eq (d₁ := d) (d₂ := d') rfl
  obtain ⟨k, hk⟩ := hsc
  have hpow : ∀ n : ℕ, (R.rot ^ n) d = d ∨ (R.rot ^ n) d = R.rot d := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg R.rot h)
      · exact Or.inl (by rw [h, hfix])
  have hinv_eq : R.rot⁻¹ d = R.rot d := by
    apply R.rot.injective
    rw [Equiv.Perm.inv_def, R.rot.apply_symm_apply]
    exact hfix.symm
  have hpow_z : ∀ m : ℤ, (R.rot ^ m) d = d ∨ (R.rot ^ m) d = R.rot d := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using hpow n
    · rw [zpow_neg, zpow_natCast]
      have hinv_pow : ∀ n : ℕ, ((R.rot ^ n)⁻¹) d = d ∨ ((R.rot ^ n)⁻¹) d = R.rot d := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
          rcases ih with h | h
          · rw [h, hinv_eq]; exact Or.inr rfl
          · rw [h, Equiv.Perm.inv_def]; exact Or.inl (R.rot.symm_apply_apply d)
      exact hinv_pow n
  rcases hpow_z k with h | h
  · exact hw1 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans h))
  · exact hw2 (congrArg (fun z : G.Dart ↦ z.snd) (hk.symm.trans h))

/-- Walking along a simple path `p : G.Walk a b` from any vertex `x ∈ p.support` to `a` or `b`
avoids any single vertex `z ≠ x` lying on the other side of `x`. -/
private lemma walk_reach_endpoint_avoid {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hsub : ∀ v ∈ p.support, v ∈ S)
    {z x : V} (hx : x ∈ p.support) (hxz : x ≠ z) :
    (∃ hz_ne : a ≠ z,
      (G.induce (S \ {z})).Reachable
        ⟨x, hsub x hx, hxz⟩ ⟨a, hsub a (Walk.start_mem_support p), hz_ne⟩) ∨
    (∃ hz_ne : b ≠ z,
      (G.induce (S \ {z})).Reachable
        ⟨x, hsub x hx, hxz⟩ ⟨b, hsub b (Walk.end_mem_support p), hz_ne⟩) := by
  classical
  have liftWalk : ∀ {u v : V} (q : G.Walk u v) (hq : ∀ w ∈ q.support, w ∈ S ∧ w ≠ z),
      (G.induce (S \ {z})).Reachable
        ⟨u, (hq u (Walk.start_mem_support q)).1, (hq u (Walk.start_mem_support q)).2⟩
        ⟨v, (hq v (Walk.end_mem_support q)).1, (hq v (Walk.end_mem_support q)).2⟩ := by
    intro u v q hq
    induction q with
    | nil => exact Reachable.rfl
    | @cons c d e hcd r ih =>
      have hc := hq c (Walk.start_mem_support _)
      have hr : ∀ w ∈ r.support, w ∈ S ∧ w ≠ z := fun w hw ↦
        hq w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
      have hd := hr d (Walk.start_mem_support r)
      have hadj : (G.induce (S \ {z})).Adj ⟨c, hc.1, hc.2⟩ ⟨d, hd.1, hd.2⟩ := hcd
      exact hadj.reachable.trans (ih hr)
  let q1 := p.takeUntil x hx
  let q2 := p.dropUntil x hx
  by_cases hz1 : z ∈ q1.support
  · right
    have hz2 : z ∉ q2.support := by
      intro hz2_mem
      have hsup := Walk.support_append q1 q2
      rw [Walk.take_spec p hx] at hsup
      have hnd := hp.support_nodup
      rw [hsup] at hnd
      have hz_tail : z ∈ q2.support.tail := by
        have hq2_eq := walk_support_eq_cons_tail q2
        rw [hq2_eq, List.mem_cons] at hz2_mem
        exact hz2_mem.resolve_left (Ne.symm hxz)
      exact (List.nodup_append.mp hnd).2.2 z hz1 z hz_tail rfl
    have hq2_ok : ∀ w ∈ q2.support, w ∈ S ∧ w ≠ z := fun w hw ↦
      ⟨hsub w (Walk.support_dropUntil_subset_support p hx hw), fun h ↦ hz2 (h ▸ hw)⟩
    exact ⟨(hq2_ok b (Walk.end_mem_support q2)).2, liftWalk q2 hq2_ok⟩
  · left
    have hq1_ok : ∀ w ∈ q1.reverse.support, w ∈ S ∧ w ≠ z := fun w hw ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact ⟨hsub w (Walk.support_takeUntil_subset_support p hx hw), fun h ↦ hz1 (h ▸ hw)⟩
    exact ⟨(hq1_ok a (Walk.end_mem_support q1.reverse)).2, liftWalk q1.reverse hq1_ok⟩

/-- **Ear addition preserves 2-vertex-connectedness**: attaching a simple path `E` between two
distinct vertices `b₁, b₂ ∈ B` whose internal vertices lie outside `B` preserves
`(G.induce _).IsVertexConnected 2`. -/
lemma isVertexConnected_two_induce_union_ear {G : SimpleGraph V} {B : Set V}
    (hB2 : (G.induce B).IsVertexConnected 2) {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (E : G.Walk b₁ b₂) (hE : E.IsPath) :
    (G.induce (B ∪ {v : V | v ∈ E.support})).IsVertexConnected 2 := by
  classical
  let B' : Set V := B ∪ {v : V | v ∈ E.support}
  have hcard3 : (3 : ENat) ≤ ENat.card B' := by
    have h3B : (3 : ENat) ≤ ENat.card B := (isVertexConnected_iff.mp hB2).1
    have hinj : Function.Injective (fun x : B ↦ (⟨x.val, Or.inl x.property⟩ : B')) :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B' → V) h)
    exact le_trans h3B (ENat.card_le_card_of_injective hinj)
  rw [isVertexConnected_iff]
  refine ⟨hcard3, fun {T} hT x y ↦ ?_⟩
  have hT_sub : T.encard ≤ 1 := by
    have hfin : T.Finite := Set.encard_lt_top_iff.mp (hT.trans (ENat.natCast_lt_top 2))
    obtain ⟨n, hn⟩ := hfin.exists_encard_eq_coe
    rw [hn] at hT ⊢; norm_cast at hT ⊢; omega
  -- Either `T = ∅` or `T = {z₀}`.
  have hT_cases : T = ∅ ∨ ∃ z₀ : B', T = {z₀} := by
    by_cases hneT : T.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hneT
      right; refine ⟨z₀, Set.Subset.antisymm (fun z hz ↦ ?_) (Set.singleton_subset_iff.mpr hz₀)⟩
      by_contra hnz
      have hpair : ({z₀, z} : Set B') ⊆ T := by rintro w (rfl | rfl) <;> assumption
      have := Set.encard_le_encard hpair
      rw [Set.encard_pair (Ne.symm hnz)] at this
      exact not_lt_of_ge (le_trans this hT_sub) (by decide)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hneT)
  -- Helper: any two vertices in `B \ TB` are connected in `(G.induce B').induce Tᶜ`.
  let TB : Set B := {b : B | (⟨b.val, Or.inl b.property⟩ : B') ∈ T}
  have hTB_lt : TB.encard < 2 := by
    have hinj : Function.Injective (fun b : TB ↦
        (⟨⟨b.val.val, Or.inl b.val.property⟩, b.property⟩ : T)) :=
      fun a c h ↦ Subtype.ext (Subtype.ext (congrArg (fun q : T ↦ q.val.val) h))
    have hle : TB.encard ≤ T.encard := by
      rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
      exact ENat.card_le_card_of_injective hinj
    exact lt_of_le_of_lt hle hT
  have hBconn : ((G.induce B).induce TBᶜ).Preconnected := (isVertexConnected_iff.mp hB2).2 hTB_lt
  have hreach_B : ∀ (a b : B) (ha : (⟨a.val, Or.inl a.property⟩ : B') ∉ T)
      (hb : (⟨b.val, Or.inl b.property⟩ : B') ∉ T),
      ((G.induce B').induce Tᶜ).Reachable ⟨⟨a.val, Or.inl a.property⟩, ha⟩ ⟨⟨b.val, Or.inl
          b.property⟩, hb⟩ := by
    intro a b ha hb
    obtain ⟨w⟩ := hBconn ⟨a, ha⟩ ⟨b, hb⟩
    let f : ((G.induce B).induce TBᶜ) →g ((G.induce B').induce Tᶜ) :=
      { toFun := fun u ↦ ⟨⟨u.val.val, Or.inl u.val.property⟩, u.property⟩
        map_rel' := id }
    exact (w.map f).reachable
  -- Every vertex `u ∈ Tᶜ` reaches some vertex of `B` in `((G.induce B').induce Tᶜ)`.
  have hreach_to_B : ∀ u : (Tᶜ : Set B'), ∃ (b : B) (hb : (⟨b.val, Or.inl b.property⟩ : B') ∉ T),
      ((G.induce B').induce Tᶜ).Reachable u ⟨⟨b.val, Or.inl b.property⟩, hb⟩ := by
    intro u
    rcases u.val.property with huB | huE
    · exact ⟨⟨u.val.val, huB⟩, u.property, Reachable.rfl⟩
    · rcases hT_cases with rfl | ⟨z₀, rfl⟩
      · have hE_sub : ∀ v ∈ E.support, v ∈ B' := fun v hv ↦ Or.inr hv
        have lift0 : ∀ {a c : V} (q : G.Walk a c) (hq : ∀ v ∈ q.support, v ∈ B'),
            ((G.induce B').induce (∅ : Set B')ᶜ).Reachable
              ⟨⟨a, hq a (Walk.start_mem_support q)⟩, Set.notMem_empty _⟩
              ⟨⟨c, hq c (Walk.end_mem_support q)⟩, Set.notMem_empty _⟩ := by
          intro a c q hq
          induction q with
          | nil => exact Reachable.rfl
          | @cons d e f hde s ih =>
            have hs : ∀ v ∈ s.support, v ∈ B' := fun v hv ↦
              hq v (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
            have hadj : ((G.induce B').induce (∅ : Set B')ᶜ).Adj
                ⟨⟨d, hq d (Walk.start_mem_support _)⟩, Set.notMem_empty _⟩
                ⟨⟨e, hs e (Walk.start_mem_support s)⟩, Set.notMem_empty _⟩ := hde
            exact hadj.reachable.trans (ih hs)
        refine ⟨⟨b₁, hb₁⟩, Set.notMem_empty _, ?_⟩
        exact lift0 (E.takeUntil u.val.val huE).reverse (fun v hv ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hv
          exact hE_sub v (Walk.support_takeUntil_subset_support E huE hv))
      · have huz : u.val.val ≠ z₀.val :=
          fun h ↦ u.property (Set.mem_singleton_iff.mpr (Subtype.ext h))
        have hE_sub : ∀ v ∈ E.support, v ∈ B' := fun v hv ↦ Or.inr hv
        let f : G.induce (B' \ {z₀.val}) →g ((G.induce B').induce ({z₀} : Set B')ᶜ) :=
          { toFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2 (congrArg Subtype.val h)⟩
            map_rel' := id }
        rcases walk_reach_endpoint_avoid E hE hE_sub huE huz with ⟨ha_ne, hr⟩ | ⟨hb_ne, hr⟩
        · exact ⟨⟨b₁, hb₁⟩, fun h ↦ ha_ne (congrArg Subtype.val h), hr.map f⟩
        · exact ⟨⟨b₂, hb₂⟩, fun h ↦ hb_ne (congrArg Subtype.val h), hr.map f⟩
  obtain ⟨b₁', hb₁', hr₁⟩ := hreach_to_B x
  obtain ⟨b₂', hb₂', hr₂⟩ := hreach_to_B y
  exact hr₁.trans ((hreach_B b₁' b₂' hb₁' hb₂').trans hr₂.symm)

/-- Adding a single vertex `v` to a finite 2-connected subset `B` of a 2-connected graph `G`
produces a finite 2-connected superset `B' ⊇ B ∪ {v}`. -/
private lemma exists_finite_twoConnected_insert {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {B : Set V} (hBfin : B.Finite)
    (hB2 : (G.induce B).IsVertexConnected 2) (v : V) :
    ∃ B' : Set V, B' ⊇ B ∧ v ∈ B' ∧ B'.Finite ∧ (G.induce B').IsVertexConnected 2 := by
  classical
  have hconn : G.Connected := h2.connected (by decide)
  have hBne : B.Nonempty := by
    have h3B : (3 : ENat) ≤ ENat.card B := (isVertexConnected_iff.mp hB2).1
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, ENat.card_coe_set_eq, Set.encard_empty] at h3B
    exact not_lt_of_ge h3B (by decide)
  suffices hstep : ∀ (n : ℕ) (B₀ : Set V), B₀.Finite → (G.induce B₀).IsVertexConnected 2 →
      ∀ (b₁ : V) (P : G.Walk v b₁), b₁ ∈ B₀ → P.IsPath → P.length ≤ n →
        (∀ x ∈ P.support.dropLast, x ∉ B₀) →
        ∃ B' : Set V, B' ⊇ B₀ ∧ v ∈ B' ∧ B'.Finite ∧ (G.induce B').IsVertexConnected 2 by
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨p⟩ := hconn v b₀
    obtain ⟨b₁, q, hb₁, hdrop, _⟩ := exists_first_hit_walk p hb₀
    let P := q.toPath
    have hPdrop : ∀ x ∈ P.val.support.dropLast, x ∉ B := by
      intro x hx
      have hx_mem : x ∈ q.support :=
        Walk.support_toPath_subset_support q (List.mem_of_mem_dropLast hx)
      have hx_ne : x ≠ b₁ := by
        intro hxb
        have hnd := P.property.support_nodup
        rw [walk_support_eq_dropLast_append P.val] at hnd
        exact (List.nodup_append.mp hnd).2.2 x hx b₁ (List.mem_singleton_self _) hxb
      rw [walk_support_eq_dropLast_append q, List.mem_append, List.mem_singleton] at hx_mem
      exact hdrop x (hx_mem.resolve_right hx_ne)
    exact hstep P.val.length B hBfin hB2 b₁ P.val hb₁ P.property le_rfl hPdrop
  intro n
  induction n with
  | zero =>
    intro B₀ hfin0 h20 b₁ P hb₁ _ hlen _
    cases P with
    | nil => exact ⟨B₀, Set.Subset.rfl, hb₁, hfin0, h20⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro B₀ hfin0 h20 b₁ P hb₁ hP hlen hPdrop
    by_cases hvB : v ∈ B₀
    · exact ⟨B₀, Set.Subset.rfl, hvB, hfin0, h20⟩
    · -- Pick `b₂ ∈ B₀ \ {b₁}`.
      have hcard3 : (3 : ENat) ≤ B₀.encard := by
        rw [← ENat.card_coe_set_eq]; exact (isVertexConnected_iff.mp h20).1
      have hex_b2 : ∃ b₂ ∈ B₀, b₂ ≠ b₁ := by
        by_contra hall; push Not at hall
        have hsub : B₀ ⊆ {b₁} := fun x hx ↦ hall x hx
        have hle := Set.encard_le_encard hsub
        rw [Set.encard_singleton] at hle
        exact not_lt_of_ge (le_trans hcard3 hle) (by decide)
      obtain ⟨b₂, hb₂, hb21⟩ := hex_b2
      have hvb1 : v ≠ b₁ := fun h ↦ hvB (h ▸ hb₁)
      obtain ⟨Q₀, hQ₀⟩ := isVertexReachable_iff_exists_walk.mp
        ((isVertexConnected_def.mp h2).2 v b₂)
        (by rw [Set.encard_singleton]; decide)
        (fun h ↦ hvb1 (Set.mem_singleton_iff.mp h))
        (fun h ↦ hb21 (Set.mem_singleton_iff.mp h))
      obtain ⟨b', Q₁, hb'B, hQ₁drop, hQ₁sub⟩ := exists_first_hit_walk Q₀ hb₂
      let Q := Q₁.toPath
      have hb'1 : b' ≠ b₁ := fun h ↦
        hQ₀ b' (hQ₁sub b' (Walk.end_mem_support Q₁)) (Set.mem_singleton_iff.mpr h)
      have hQ_drop : ∀ x ∈ Q.val.support.dropLast, x ∉ B₀ := by
        intro x hx
        have hx_mem : x ∈ Q₁.support :=
          Walk.support_toPath_subset_support Q₁ (List.mem_of_mem_dropLast hx)
        have hx_ne : x ≠ b' := by
          intro hxb
          have hnd := Q.property.support_nodup
          rw [walk_support_eq_dropLast_append Q.val] at hnd
          exact (List.nodup_append.mp hnd).2.2 x hx b' (List.mem_singleton_self _) hxb
        rw [walk_support_eq_dropLast_append Q₁, List.mem_append, List.mem_singleton] at hx_mem
        exact hQ₁drop x (hx_mem.resolve_right hx_ne)
      -- Take the first hit of `Q.1.reverse` (from `b'` to `v`) on `P.support`.
      obtain ⟨w, Qrev, hwP, hQrev_drop, hQrev_sub⟩ :=
        exists_first_hit_walk Q.val.reverse (T := {x | x ∈ P.support}) (Walk.start_mem_support P)
      let Qsuf := Qrev.toPath.val.reverse
      have hQsuf_path : Qsuf.IsPath := Qrev.toPath.property.reverse
      have hw_ne_b1 : w ≠ b₁ := by
        intro hwb1
        have hwQ : w ∈ Q.val.support := by
          have := hQrev_sub w (Walk.end_mem_support Qrev)
          rwa [Walk.support_reverse, List.mem_reverse] at this
        exact hQ₀ w (hQ₁sub w (Walk.support_toPath_subset_support Q₁ hwQ))
          (Set.mem_singleton_iff.mpr hwb1)
      have hQsuf_tail_notP : ∀ x ∈ Qsuf.support.tail, x ∉ P.support := by
        intro x hx
        have hx' : x ∈ Qrev.toPath.val.support.dropLast := by
          have hrev : Qsuf.support = Qrev.toPath.val.support.reverse := Walk.support_reverse _
          rw [hrev, walk_support_eq_dropLast_append Qrev.toPath.val, List.reverse_append,
            List.reverse_singleton, List.singleton_append, List.tail_cons, List.mem_reverse] at hx
          exact hx
        have hx_ne_w : x ≠ w := by
          intro hxw
          have hnd := Qrev.toPath.property.support_nodup
          rw [walk_support_eq_dropLast_append Qrev.toPath.val] at hnd
          exact (List.nodup_append.mp hnd).2.2 x hx' w (List.mem_singleton_self _) hxw
        have hx_mem : x ∈ Qrev.support :=
          Walk.support_toPath_subset_support Qrev (List.mem_of_mem_dropLast hx')
        rw [walk_support_eq_dropLast_append Qrev, List.mem_append, List.mem_singleton] at hx_mem
        exact hQrev_drop x (hx_mem.resolve_right hx_ne_w)
      have hQsuf_notB : ∀ x ∈ Qsuf.support, x ≠ b' → x ∉ B₀ := by
        intro x hx hxb'
        have hxQ : x ∈ Q.val.support := by
          rw [Walk.support_reverse, List.mem_reverse] at hx
          have := hQrev_sub x (Walk.support_toPath_subset_support Qrev hx)
          rwa [Walk.support_reverse, List.mem_reverse] at this
        rw [walk_support_eq_dropLast_append Q.val, List.mem_append, List.mem_singleton] at hxQ
        exact hQ_drop x (hxQ.resolve_right hxb')
      let Psuf := P.dropUntil w hwP
      have hPsuf_path : Psuf.IsPath := hP.dropUntil hwP
      let E : G.Walk b₁ b' := Psuf.reverse.append Qsuf
      have hE_path : E.IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        refine List.nodup_append.mpr ⟨hPsuf_path.reverse.support_nodup,
          hQsuf_path.support_nodup.tail, fun a ha c hc hac ↦ ?_⟩
        subst hac
        rw [Walk.support_reverse, List.mem_reverse] at ha
        exact hQsuf_tail_notP a hc (Walk.support_dropUntil_subset_support P hwP ha)
      let B₁ : Set V := B₀ ∪ {x : V | x ∈ E.support}
      have hB₁_fin : B₁.Finite := hfin0.union (List.finite_toSet E.support)
      have hB₁_2 : (G.induce B₁).IsVertexConnected 2 :=
        isVertexConnected_two_induce_union_ear h20 hb₁ hb'B E hE_path
      have hwB₁ : w ∈ B₁ := Or.inr (by
        change w ∈ E.support
        rw [Walk.support_append, List.mem_append]
        exact Or.inl (Walk.end_mem_support Psuf.reverse))
      -- `P.takeUntil w hwP` is a path from `v` to `w ∈ B₁` of length `< P.length ≤ n + 1`.
      let Ppre := P.takeUntil w hwP
      have hPpre_lt : Ppre.length < P.length := by
        have hsum : Ppre.length + Psuf.length = P.length := by
          have := congrArg Walk.length (Walk.take_spec P hwP)
          rwa [Walk.length_append] at this
        have hPsuf_pos : 0 < Psuf.length := by
          cases hPs : Psuf with
          | nil => exact (hw_ne_b1 rfl).elim
          | cons _ _ => simp
        omega
      obtain ⟨b'', P₂, hb''B₁, hP₂drop, hP₂sub⟩ := exists_first_hit_walk Ppre hwB₁
      let P' := P₂.toPath
      have hP'_len : P'.val.length ≤ n := by
        have hsub : P'.val.support ⊆ Ppre.support := fun x hx ↦
          hP₂sub x (Walk.support_toPath_subset_support P₂ hx)
        have hnodup := P'.property.support_nodup
        have hcard_le : P'.val.support.length ≤ Ppre.support.length := by
          have h1 : P'.val.support.toFinset.card ≤ Ppre.support.toFinset.card :=
            Finset.card_le_card fun x hx ↦
              List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
          rw [List.toFinset_card_of_nodup hnodup,
            List.toFinset_card_of_nodup (hP.takeUntil hwP).support_nodup] at h1
          exact h1
        rw [Walk.length_support, Walk.length_support] at hcard_le
        omega
      have hP'_drop : ∀ x ∈ P'.val.support.dropLast, x ∉ B₁ := by
        intro x hx
        have hx_mem : x ∈ P₂.support :=
          Walk.support_toPath_subset_support P₂ (List.mem_of_mem_dropLast hx)
        have hx_ne : x ≠ b'' := by
          intro hxb
          have hnd := P'.property.support_nodup
          rw [walk_support_eq_dropLast_append P'.val] at hnd
          exact (List.nodup_append.mp hnd).2.2 x hx b'' (List.mem_singleton_self _) hxb
        rw [walk_support_eq_dropLast_append P₂, List.mem_append, List.mem_singleton] at hx_mem
        exact hP₂drop x (hx_mem.resolve_right hx_ne)
      obtain ⟨B', hB'sub, hvB', hB'fin, hB'2⟩ :=
        ih B₁ hB₁_fin hB₁_2 b'' P'.val hb''B₁ P'.property hP'_len hP'_drop
      exact ⟨B', Set.subset_union_left.trans hB'sub, hvB', hB'fin, hB'2⟩

/-- **Finite 2-Connected Exhaustion**: in any 3-vertex-connected graph `G`, every finite set `B₀`
extends to a finite set `B ⊇ B₀` with `4 ≤ B.encard` and `(G.induce B).IsVertexConnected 2`. -/
theorem exists_finite_twoConnected_superset {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {B₀ : Set V} (hB₀ : B₀.Finite) :
    ∃ B : Set V, B₀ ⊆ B ∧ B.Finite ∧ 4 ≤ B.encard ∧ (G.induce B).IsVertexConnected 2 := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.two_of_three
  have hcard4 : (4 : ENat) ≤ ENat.card V := (isVertexConnected_iff.mp h3).1
  have hneV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [← Set.encard_univ, Set.univ_eq_empty_iff.mpr h, Set.encard_empty] at hcard4
    exact not_lt_of_ge hcard4 (by decide)
  -- Step 1: Build an initial finite 2-connected set `B_init` from a simple cycle.
  obtain ⟨x⟩ := hneV
  obtain ⟨y, _, _, hxy⟩ := h3.exists_adj_ne_two_gen x x x
  obtain ⟨z, hzy, _, hxz⟩ := h3.exists_adj_ne_two_gen x y x
  obtain ⟨P₀, hP₀⟩ := isVertexReachable_iff_exists_walk.mp
    ((isVertexConnected_def.mp h2).2 y z)
    (by rw [Set.encard_singleton]; decide)
    (fun h ↦ hxy.ne' (Set.mem_singleton_iff.mp h))
    (fun h ↦ hxz.ne' (Set.mem_singleton_iff.mp h))
  let P := P₀.toPath
  have hxP : x ∉ P.val.support := fun hx ↦
    hP₀ x (Walk.support_toPath_subset_support P₀ hx) (Set.mem_singleton x)
  let B_init : Set V := insert x {v : V | v ∈ P.val.support}
  have hB_init_fin : B_init.Finite := (List.finite_toSet P.val.support).insert x
  have hB_init_2 : (G.induce B_init).IsVertexConnected 2 := by
    have hcard3 : (3 : ENat) ≤ ENat.card B_init := by
      have hsub : ({x, y, z} : Set V) ⊆ B_init := by
        rintro v (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Walk.start_mem_support P.val)
        · exact Or.inr (Walk.end_mem_support P.val)
      have h3le : (3 : ENat) ≤ B_init.encard := by
        calc (3 : ENat) = ({x, y, z} : Set V).encard := by
              rw [Set.encard_insert_of_notMem
                (by rintro (rfl | rfl) <;> [exact hxy.ne rfl; exact hxz.ne rfl]),
                Set.encard_pair (Ne.symm hzy)]; decide
          _ ≤ B_init.encard := Set.encard_le_encard hsub
      rwa [ENat.card_coe_set_eq]
    rw [isVertexConnected_iff]
    refine ⟨hcard3, fun {T} hT a b ↦ ?_⟩
    have hT_sub : T.encard ≤ 1 := by
      have hfin : T.Finite := Set.encard_lt_top_iff.mp (hT.trans (ENat.natCast_lt_top 2))
      obtain ⟨n, hn⟩ := hfin.exists_encard_eq_coe
      rw [hn] at hT ⊢; norm_cast at hT ⊢; omega
    have hT_cases : T = ∅ ∨ ∃ z₀ : B_init, T = {z₀} := by
      by_cases hneT : T.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hneT
        right; refine ⟨z₀, Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr hz₀)⟩
        by_contra hnw
        have hpair : ({z₀, w} : Set B_init) ⊆ T := by rintro u (rfl | rfl) <;> assumption
        have := Set.encard_le_encard hpair
        rw [Set.encard_pair (Ne.symm hnw)] at this
        exact not_lt_of_ge (le_trans this hT_sub) (by decide)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hneT)
    have hPsub : ∀ v ∈ P.val.support, v ∈ B_init := fun v hv ↦ Or.inr hv
    rcases hT_cases with rfl | ⟨z₀, rfl⟩
    · -- Every vertex connects to `y`.
      have hto_y : ∀ u : ((∅ : Set B_init)ᶜ : Set B_init),
          ((G.induce B_init).induce (∅ : Set B_init)ᶜ).Reachable u
            ⟨⟨y, Or.inr (Walk.start_mem_support P.val)⟩, Set.notMem_empty _⟩ := by
        intro u
        rcases u.val.property with hux | huP
        · have hadj : ((G.induce B_init).induce (∅ : Set B_init)ᶜ).Adj u
              ⟨⟨y, Or.inr (Walk.start_mem_support P.val)⟩, Set.notMem_empty _⟩ := by
            change G.Adj u.val.val y
            rw [hux]; exact hxy
          exact hadj.reachable
        · have lift0 : ∀ {c d : V} (q : G.Walk c d) (hq : ∀ v ∈ q.support, v ∈ B_init),
              ((G.induce B_init).induce (∅ : Set B_init)ᶜ).Reachable
                ⟨⟨c, hq c (Walk.start_mem_support q)⟩, Set.notMem_empty _⟩
                ⟨⟨d, hq d (Walk.end_mem_support q)⟩, Set.notMem_empty _⟩ := by
            intro c d q hq
            induction q with
            | nil => exact Reachable.rfl
            | @cons e f g hef s ih =>
              have hs : ∀ v ∈ s.support, v ∈ B_init := fun v hv ↦
                hq v (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
              have hadj : ((G.induce B_init).induce (∅ : Set B_init)ᶜ).Adj
                  ⟨⟨e, hq e (Walk.start_mem_support _)⟩, Set.notMem_empty _⟩
                  ⟨⟨f, hs f (Walk.start_mem_support s)⟩, Set.notMem_empty _⟩ := hef
              exact hadj.reachable.trans (ih hs)
          exact lift0 (P.val.takeUntil u.val.val huP).reverse (fun v hv ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hv
            exact hPsub v (Walk.support_takeUntil_subset_support P.val huP hv))
      exact (hto_y a).trans (hto_y b).symm
    · by_cases hz₀x : z₀.val = x
      · -- `x` is removed; remaining vertices are `P.1.support`, connected along `P.1`.
        have hto_y : ∀ u : (({z₀} : Set B_init)ᶜ : Set B_init),
            ((G.induce B_init).induce ({z₀} : Set B_init)ᶜ).Reachable u
              ⟨⟨y, Or.inr (Walk.start_mem_support P.val)⟩,
                fun h ↦ hxy.ne'
                  ((congrArg Subtype.val (Set.mem_singleton_iff.mp h)).trans hz₀x)⟩ := by
          intro u
          have hux : u.val.val ≠ x := fun h ↦
            u.property (Set.mem_singleton_iff.mpr (Subtype.ext (h.trans hz₀x.symm)))
          have huP : u.val.val ∈ P.val.support := u.val.property.resolve_left hux
          let f : G.induce (B_init \ {z₀.val}) →g ((G.induce B_init).induce ({z₀} : Set B_init)ᶜ) :=
            { toFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2
                (congrArg Subtype.val h)⟩
              map_rel' := id }
          have lift_q : ∀ {c d : V} (q : G.Walk c d) (hq : ∀ v ∈ q.support, v ∈ P.val.support),
              (G.induce (B_init \ {z₀.val})).Reachable
                ⟨c, hPsub c (hq c (Walk.start_mem_support q)),
                    fun h ↦ hxP (((Set.mem_singleton_iff.mp h).trans hz₀x) ▸
                      hq c (Walk.start_mem_support q))⟩
                ⟨d, hPsub d (hq d (Walk.end_mem_support q)),
                    fun h ↦ hxP (((Set.mem_singleton_iff.mp h).trans hz₀x) ▸
                      hq d (Walk.end_mem_support q))⟩ := by
            intro c d q hq
            induction q with
            | nil => exact Reachable.rfl
            | @cons e g k heg s ih =>
              have hs : ∀ v ∈ s.support, v ∈ P.val.support := fun v hv ↦
                hq v (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
              have hadj : (G.induce (B_init \ {z₀.val})).Adj
                  ⟨e, hPsub e (hq e (Walk.start_mem_support _)),
                    fun h ↦ hxP (((Set.mem_singleton_iff.mp h).trans hz₀x) ▸
                      hq e (Walk.start_mem_support _))⟩
                  ⟨g, hPsub g (hs g (Walk.start_mem_support s)),
                    fun h ↦ hxP (((Set.mem_singleton_iff.mp h).trans hz₀x) ▸
                      hs g (Walk.start_mem_support s))⟩ := heg
              exact hadj.reachable.trans (ih hs)
          exact (lift_q (P.val.takeUntil u.val.val huP).reverse (fun v hv ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hv
            exact Walk.support_takeUntil_subset_support P.val huP hv)).map f
        exact (hto_y a).trans (hto_y b).symm
      · -- `z₀ ≠ x`; every vertex in `B_init \ {z₀}` reaches `x`.
        have hxT : (⟨x, Or.inl rfl⟩ : B_init) ∉ ({z₀} : Set B_init) :=
          fun h ↦ hz₀x (congrArg Subtype.val (Set.mem_singleton_iff.mp h)).symm
        have hto_x : ∀ u : (({z₀} : Set B_init)ᶜ : Set B_init),
            ((G.induce B_init).induce ({z₀} : Set B_init)ᶜ).Reachable u ⟨⟨x, Or.inl rfl⟩, hxT⟩ := by
          intro u
          by_cases hux : u.val.val = x
          · have : u = ⟨⟨x, Or.inl rfl⟩, hxT⟩ := Subtype.ext (Subtype.ext hux)
            rw [this]
          · have huP : u.val.val ∈ P.val.support := u.val.property.resolve_left hux
            have huz : u.val.val ≠ z₀.val :=
                fun h ↦ u.property (Set.mem_singleton_iff.mpr (Subtype.ext h))
            let f : G.induce (B_init \ {z₀.val}) →g ((G.induce B_init).induce
                ({z₀} : Set B_init)ᶜ) :=
              { toFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun h ↦ w.property.2
                  (congrArg Subtype.val h)⟩
                map_rel' := id }
            rcases walk_reach_endpoint_avoid P.val P.property hPsub huP huz with ⟨hy_ne, hr⟩ |
                ⟨hz_ne, hr⟩
            · have hadj : ((G.induce B_init).induce ({z₀} : Set B_init)ᶜ).Adj
                  (f ⟨y, hPsub y (Walk.start_mem_support P.val), hy_ne⟩) ⟨⟨x, Or.inl rfl⟩, hxT⟩ :=
                hxy.symm
              exact (hr.map f).trans hadj.reachable
            · have hadj : ((G.induce B_init).induce ({z₀} : Set B_init)ᶜ).Adj
                  (f ⟨z, hPsub z (Walk.end_mem_support P.val), hz_ne⟩) ⟨⟨x, Or.inl rfl⟩, hxT⟩ :=
                hxz.symm
              exact (hr.map f).trans hadj.reachable
        exact (hto_x a).trans (hto_x b).symm
  -- Step 2: Iteratively insert all vertices of `B₀` into `B_init`.
  have hadd_finset : ∀ (F : Finset V), ∃ B : Set V,
      (F : Set V) ⊆ B ∧ B_init ⊆ B ∧ B.Finite ∧ (G.induce B).IsVertexConnected 2 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨B_init, by simp, Set.Subset.rfl, hB_init_fin, hB_init_2⟩
    | @insert a s _ ih =>
      obtain ⟨B, hsB, hinitB, hBfin, hB2⟩ := ih
      obtain ⟨B', hBB', haB', hB'fin, hB'2⟩ := exists_finite_twoConnected_insert h2 hBfin hB2 a
      refine ⟨B', ?_, hinitB.trans hBB', hB'fin, hB'2⟩
      intro v hv
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hv
      rcases hv with rfl | hvs
      · exact haB'
      · exact hBB' (hsB hvs)
  obtain ⟨B₁, hB₀B₁, _, hB₁fin, hB₁2⟩ := hadd_finset hB₀.toFinset
  have hB₀sub : B₀ ⊆ B₁ := fun v hv ↦ hB₀B₁ (hB₀.mem_toFinset.mpr hv)
  -- Step 3: Ensure `4 ≤ B.encard`.
  by_cases hB₁4 : 4 ≤ B₁.encard
  · exact ⟨B₁, hB₀sub, hB₁fin, hB₁4, hB₁2⟩
  · have hB₁3 : (3 : ENat) ≤ B₁.encard := by
      rw [← ENat.card_coe_set_eq]; exact (isVertexConnected_iff.mp hB₁2).1
    have hex_extra : ∃ w : V, w ∉ B₁ := by
      by_contra hall; push Not at hall
      have huniv : B₁ = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [huniv, Set.encard_univ] at hB₁4
      exact hB₁4 hcard4
    obtain ⟨w, hw⟩ := hex_extra
    obtain ⟨B, hB₁B, hwB, hBfin, hB2⟩ := exists_finite_twoConnected_insert h2 hB₁fin hB₁2 w
    have hB4 : 4 ≤ B.encard := by
      calc (4 : ENat) = 3 + 1 := by decide
        _ ≤ B₁.encard + 1 := by gcongr
        _ = (insert w B₁).encard := (Set.encard_insert_of_notMem hw).symm
        _ ≤ B.encard := Set.encard_le_encard (Set.insert_subset hwB hB₁B)
    exact ⟨B, hB₀sub.trans hB₁B, hBfin, hB4, hB2⟩

end TwoConnectedExhaustion

end SimpleGraph
