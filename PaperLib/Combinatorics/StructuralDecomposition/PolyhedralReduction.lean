module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMap
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralStar
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralLifting
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralDeg3

/-!
# Steinitz Degree-3 Map Reduction and Inductive Realization

Defines the inductive reduction predicate `SimpleGraph.ReducesToK4` and constructs the exact
dart-reuse degree-$3$ vertex reduction for any `PolyhedralMap` with more than $12$ darts:

1. **Inductive Realization (`realizesMap_of_reducesToK4`)**: lifts realizations from $K_4$ across
   polar duality and `IsDeg3Slice` steps.
2. **Dart Reindexing (`PolyhedralMap.reindex`)**: transports a `PolyhedralMap` and `IsDeg3Slice`
   across a bijection of dart sets.
3. **Unified Degree-$3$ Vertex Reduction**: finishes the face-orbit, Euler-characteristic, and
   `IsDeg3Slice` verification on top of `PolyhedralDeg3`, yielding:
   - `exists_deg3_reduction_strict`: when at least one incident face is a triangle, $|D'| < |D|$.
   - `exists_deg3_reduction_case0`: when no incident face is a triangle, $D' = D$ with exact
     degree, face-size, and $4$-face neighborhood identities for the Reidemeister-III move.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralReduction

open Equiv Equiv.Perm TauCeti

/-! ### 1. Inductive Steinitz Reduction Predicate and Orbit Helpers -/

/-- Inductive Steinitz reduction predicate: a polyhedral map reduces to $K_4$ via polar duality
and degree-$3$ vertex reductions. -/
inductive ReducesToK4 : ∀ {D : Type} [Fintype D], PolyhedralMap D → Prop
  | base {D : Type} [Fintype D] (M : PolyhedralMap D) (h : Nat.card M.Vert = 4) :
      ReducesToK4 M
  | dual {D : Type} [Fintype D] {M : PolyhedralMap D} (h : ReducesToK4 M.dual) :
      ReducesToK4 M
  | deg3 {D' D : Type} [Fintype D'] [Fintype D] {M' : PolyhedralMap D'} {M : PolyhedralMap D}
      (hslice : IsDeg3Slice M'.dual M.dual) (h : ReducesToK4 M') :
      ReducesToK4 M

/-- Every polyhedral map satisfying `ReducesToK4` admits a dual-symmetric polyhedral
realization. -/
theorem realizesMap_of_reducesToK4 {D : Type} [Fintype D] {M : PolyhedralMap D}
    (h : ReducesToK4 M) : RealizesMap M := by
  induction h with
  | base M h4 => exact realizesMap_of_card_four M h4
  | @dual D _ M _ ih =>
    rw [← M.dual_dual]
    exact ih.dual
  | @deg3 D' D _ _ M' M hslice _ ih =>
    rw [← M.dual_dual]
    exact (realizesMap_of_isDeg3Slice hslice ih.dual).dual

/-- Every polyhedral map with at most $12$ darts has exactly $4$ vertices. -/
theorem natCard_vert_eq_four_of_card_le_twelve {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h : Fintype.card D ≤ 12) : Nat.card M.Vert = 4 := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  have h4 : 4 ≤ Fintype.card M.Vert := by
    have := M.four_le_natCard_vert
    rwa [Nat.card_eq_fintype_card] at this
  have hsum : ∑ v : M.Vert, M.degree v = Fintype.card D := by
    have hcard : ∀ v : M.Vert,
        M.degree v = (Finset.univ.filter fun d : D ↦ M.vertOf d = v).card := fun v ↦ by
      rw [M.degree_def, ← Set.ncard_coe_finset]
      congr 1; ext d; simp
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext d; simp
    · intro u _ v _ huv
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro d ⟨_, rfl⟩ ⟨_, hEq⟩
      exact huv hEq
  have hge : 3 * Fintype.card M.Vert ≤ Fintype.card D := by
    calc 3 * Fintype.card M.Vert
        = ∑ _v : M.Vert, 3 := by simp [mul_comm]
      _ ≤ ∑ v : M.Vert, M.degree v := Finset.sum_le_sum fun v _ ↦ M.three_le_degree v
      _ = Fintype.card D := hsum
  rw [Nat.card_eq_fintype_card]
  omega

private theorem two_mul_orbitCount_of_involutive_ne {X : Type} [Fintype X] {α : Perm X}
    (hinv : Function.Involutive α) (hne : ∀ x : X, α x ≠ x) :
    2 * orbitCount α = Fintype.card X := by
  classical
  let : Fintype (dartVert α) := @Fintype.ofFinite _ (Quotient.finite _)
  have hcard : ∀ q : dartVert α,
      (Finset.univ.filter fun x : X ↦ dartVertMk α x = q).card = 2 := fun q ↦ by
    refine Quotient.inductionOn q fun x ↦ ?_
    change (Finset.univ.filter fun y : X ↦ dartVertMk α y = dartVertMk α x).card = 2
    have hset : (Finset.univ.filter fun y : X ↦ dartVertMk α y = dartVertMk α x) =
        ({x, α x} : Finset X) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, dartVertMk_eq_iff]
      constructor
      · intro hsc
        obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc.symm
        have hpow : ∀ m : ℕ, (α ^ m) x = x ∨ (α ^ m) x = α x := fun m ↦ by
          induction m with
          | zero => left; rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h]
            · left; rw [h, hinv x]
        rcases hpow k with h | h
        · left; exact hk.symm.trans h
        · right; exact hk.symm.trans h
      · rintro (rfl | rfl)
        · exact .rfl
        · exact ⟨-1, by simp⟩
    rw [hset, Finset.card_pair (hne x).symm]
  have hsum : ∑ q : dartVert α, (Finset.univ.filter fun x : X ↦ dartVertMk α x = q).card =
      Fintype.card X := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro q₁ _ q₂ _ hne'
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro x ⟨_, rfl⟩ ⟨_, hEq⟩; exact hne' hEq
  simp_rw [hcard] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card] at hsum
  rw [orbitCount_def]
  change 2 * Nat.card (dartVert α) = Fintype.card X
  rw [Fintype.card_eq_nat_card]
  omega

private theorem pretransitive_of_connected_dartGraph {X : Type}
    {ρ α : Perm X} (hα : Function.Involutive α)
    (hconn : (dartGraph ρ α).Connected) :
    MulAction.IsPretransitive (Subgroup.closure ({ρ, α} : Set (Perm X))) X := by
  let G : Subgroup (Perm X) := Subgroup.closure ({ρ, α} : Set (Perm X))
  have hρ : ρ ∈ G := Subgroup.subset_closure (by simp)
  have hαG : α ∈ G := Subgroup.subset_closure (by simp)
  have hsc_G : ∀ a b : X, ρ.SameCycle a b → ∃ g : G, (g : Perm X) a = b :=
    fun a b ⟨z, hz⟩ ↦ ⟨⟨ρ ^ z, zpow_mem hρ z⟩, hz⟩
  have hwalk : ∀ {u v : dartVert ρ} (_ : (dartGraph ρ α).Walk u v) {a b : X},
      dartVertMk ρ a = u → dartVertMk ρ b = v → ∃ g : G, (g : Perm X) a = b := by
    intro u v W
    induction W with
    | nil =>
      intro a b ha hb
      exact hsc_G a b (dartVertMk_eq_iff.mp (ha.trans hb.symm))
    | @cons u m v hadj W' ih =>
      intro a b ha hb
      obtain ⟨_, e, heu, hem⟩ := (dartGraph_adj_iff hα).mp hadj
      obtain ⟨g₁, hg₁⟩ := hsc_G a e (dartVertMk_eq_iff.mp (ha.trans heu.symm))
      obtain ⟨g₂, hg₂⟩ := ih hem hb
      refine ⟨g₂ * ⟨α, hαG⟩ * g₁, ?_⟩
      change (g₂ : Perm X) (α ((g₁ : Perm X) a)) = b
      rw [hg₁, hg₂]
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨W⟩ := hconn.preconnected (dartVertMk ρ a) (dartVertMk ρ b)
  obtain ⟨g, hg⟩ := hwalk W rfl rfl
  exact ⟨g, hg⟩

/-! ### 2. Transporting a `PolyhedralMap` along a Dart Equivalence -/

private def permCongrMulEquiv {D₁ D₂ : Type} (e : D₁ ≃ D₂) :
    Perm D₁ ≃* Perm D₂ where
  toEquiv := e.permCongr
  map_mul' := Equiv.permCongr_mul e

private theorem permCongr_zpow_apply {D₁ D₂ : Type} (e : D₁ ≃ D₂)
    (σ : Perm D₁) (k : ℤ) (d : D₂) :
    ((e.permCongr σ) ^ k) d = e ((σ ^ k) (e.symm d)) := by
  have h : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
    (map_zpow (permCongrMulEquiv e) σ k).symm
  rw [h, Equiv.permCongr_apply]

/-- Transport a `PolyhedralMap` along a bijection of dart sets. -/
def PolyhedralMap.reindex {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) : PolyhedralMap D₂ where
  rot := e.permCongr M.rot
  inv := e.permCongr M.inv
  inv_involutive d := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, M.inv_inv, Equiv.apply_symm_apply]
  inv_ne_self d h := by
    simp only [Equiv.permCongr_apply] at h
    exact M.inv_ne_self (e.symm d) (e.injective (h.trans (e.apply_symm_apply d).symm))
  pretransitive := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, hgx⟩ := M.pretransitive.exists_smul_eq (e.symm x) (e.symm y)
    have hmem : e.permCongr g ∈ Subgroup.closure
        ({e.permCongr M.rot, e.permCongr M.inv} : Set (Perm D₂)) := by
      have hmap : Subgroup.map (permCongrMulEquiv e).toMonoidHom
          (Subgroup.closure ({M.rot, M.inv} : Set (Perm D₁))) =
          Subgroup.closure ({e.permCongr M.rot, e.permCongr M.inv} : Set (Perm D₂)) := by
        rw [MonoidHom.map_closure, Set.image_pair]; rfl
      rw [← hmap]
      exact ⟨g, hg, rfl⟩
    refine ⟨⟨e.permCongr g, hmem⟩, ?_⟩
    change e (g (e.symm x)) = y
    have hgx' : g (e.symm x) = e.symm y := hgx
    rw [hgx', Equiv.apply_symm_apply]
  eulerChar_eq_two := by
    rw [dartEulerChar_permCongr e M.rot M.inv]
    exact M.eulerChar_eq_two
  no_loops d h := by
    rcases h with ⟨k, hk⟩
    rw [permCongr_zpow_apply, Equiv.permCongr_apply] at hk
    exact M.no_loops (e.symm d) ⟨k, e.injective hk⟩
  no_parallel d₁ d₂ h1 h2 := by
    rcases h1 with ⟨k₁, hk₁⟩
    rcases h2 with ⟨k₂, hk₂⟩
    rw [permCongr_zpow_apply] at hk₁ hk₂
    have ha : (M.rot ^ k₁) (e.symm d₁) = e.symm d₂ :=
      e.injective (hk₁.trans (e.apply_symm_apply d₂).symm)
    have hb : (M.rot ^ k₂) (M.inv (e.symm d₁)) = M.inv (e.symm d₂) := by
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk₂
      exact e.injective hk₂
    exact e.symm.injective (M.no_parallel (e.symm d₁) (e.symm d₂) ⟨k₁, ha⟩ ⟨k₂, hb⟩)
  vertexConnected_three := by
    have hsc : ∀ a b : D₁, (e.permCongr M.rot).SameCycle (e a) (e b) ↔ M.rot.SameCycle a b :=
      fun a b ↦ by
        constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
        · rw [permCongr_zpow_apply, Equiv.symm_apply_apply] at hk
          exact e.injective hk
        · rw [permCongr_zpow_apply, Equiv.symm_apply_apply, hk]
    let eqv : M.Vert ≃ dartVert (e.permCongr M.rot) :=
      { toFun := Quotient.map e fun a b hab ↦ (hsc a b).mpr hab
        invFun := Quotient.map e.symm fun a b hab ↦
          (hsc (e.symm a) (e.symm b)).mp (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
        left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
          change dartVertMk M.rot (e.symm (e a)) = dartVertMk M.rot a; simp
        right_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
          change dartVertMk (e.permCongr M.rot) (e (e.symm a)) =
            dartVertMk (e.permCongr M.rot) a; simp }
    have hinv2 : Function.Involutive (e.permCongr M.inv) := fun d ↦ by
      simp [Equiv.permCongr_apply, M.inv_inv]
    let iso : M.graph ≃g dartGraph (e.permCongr M.rot) (e.permCongr M.inv) :=
      { toEquiv := eqv
        map_rel_iff' := fun {u v} ↦ by
          rw [dartGraph_adj_iff hinv2, M.graph_adj_iff]
          constructor
          · rintro ⟨hne, d, hd1, hd2⟩
            refine ⟨fun h ↦ hne (congrArg eqv h), e.symm d, ?_, ?_⟩
            · exact eqv.injective (by
                have hmk : eqv (dartVertMk M.rot (e.symm d)) =
                    dartVertMk (e.permCongr M.rot) d := by
                  change dartVertMk (e.permCongr M.rot) (e (e.symm d)) = _
                  simp
                exact hmk.trans hd1)
            · exact eqv.injective (by
                have hmk : eqv (dartVertMk M.rot (M.inv (e.symm d))) =
                    dartVertMk (e.permCongr M.rot) ((e.permCongr M.inv) d) := rfl
                exact hmk.trans hd2)
          · rintro ⟨hne, d, hd1, hd2⟩
            refine ⟨fun h ↦ hne (eqv.injective h), e d, ?_, ?_⟩
            · exact congrArg eqv hd1
            · have hmk : dartVertMk (e.permCongr M.rot) ((e.permCongr M.inv) (e d)) =
                  eqv (M.vertOf (M.inv d)) := by
                change dartVertMk (e.permCongr M.rot) (e (M.inv (e.symm (e d)))) =
                  dartVertMk (e.permCongr M.rot) (e (M.inv d))
                simp
              exact hmk.trans (congrArg eqv hd2) }
    exact iso.isVertexConnected_iff.mpr M.vertexConnected_three

@[simp]
theorem PolyhedralMap.reindex_rot {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) (d : D₂) :
    (M.reindex e).rot d = e (M.rot (e.symm d)) := rfl

@[simp]
theorem PolyhedralMap.reindex_inv {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) (d : D₂) :
    (M.reindex e).inv d = e (M.inv (e.symm d)) := rfl

/-- Vertex equivalence induced by `PolyhedralMap.reindex`. -/
def PolyhedralMap.reindexVertEquiv {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) : M.Vert ≃ (M.reindex e).Vert :=
  have hsc : ∀ a b : D₁, (M.reindex e).rot.SameCycle (e a) (e b) ↔ M.rot.SameCycle a b :=
    fun a b ↦ by
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · change ((e.permCongr M.rot) ^ k) (e a) = e b at hk
        rw [permCongr_zpow_apply, Equiv.symm_apply_apply] at hk
        exact e.injective hk
      · change ((e.permCongr M.rot) ^ k) (e a) = e b
        rw [permCongr_zpow_apply, Equiv.symm_apply_apply, hk]
  { toFun := Quotient.map e fun a b hab ↦ (hsc a b).mpr hab
    invFun := Quotient.map e.symm fun a b hab ↦
      (hsc (e.symm a) (e.symm b)).mp (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
      change M.vertOf (e.symm (e a)) = M.vertOf a; simp
    right_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
      change (M.reindex e).vertOf (e (e.symm a)) = (M.reindex e).vertOf a; simp }

/-- Face equivalence induced by `PolyhedralMap.reindex`. -/
def PolyhedralMap.reindexFaceEquiv {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) : M.Face ≃ (M.reindex e).Face :=
  have hfr : (M.reindex e).faceRot = e.permCongr M.faceRot := by
    rw [PolyhedralMap.faceRot_def, PolyhedralMap.faceRot_def]
    exact (Equiv.permCongr_mul e M.inv M.rot).symm
  have hsc : ∀ a b : D₁,
      (M.reindex e).faceRot.SameCycle (e a) (e b) ↔ M.faceRot.SameCycle a b := fun a b ↦ by
    rw [hfr]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · rw [permCongr_zpow_apply, Equiv.symm_apply_apply] at hk
      exact e.injective hk
    · rw [permCongr_zpow_apply, Equiv.symm_apply_apply, hk]
  { toFun := Quotient.map e fun a b hab ↦ (hsc a b).mpr hab
    invFun := Quotient.map e.symm fun a b hab ↦
      (hsc (e.symm a) (e.symm b)).mp (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
      change M.faceOf (e.symm (e a)) = M.faceOf a; simp
    right_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
      change (M.reindex e).faceOf (e (e.symm a)) = (M.reindex e).faceOf a; simp }

@[simp]
theorem PolyhedralMap.reindexVertEquiv_vertOf {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) (d : D₁) :
    M.reindexVertEquiv e (M.vertOf d) = (M.reindex e).vertOf (e d) := rfl

@[simp]
theorem PolyhedralMap.reindexFaceEquiv_faceOf {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) (d : D₁) :
    M.reindexFaceEquiv e (M.faceOf d) = (M.reindex e).faceOf (e d) := rfl

private theorem PolyhedralMap.reindex_incident_iff {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (M : PolyhedralMap D₁) (e : D₁ ≃ D₂) (v : M.Vert) (f : M.Face) :
    (M.reindex e).Incident (M.reindexVertEquiv e v) (M.reindexFaceEquiv e f) ↔
      M.Incident v f := by
  constructor
  · rintro ⟨d, hdv, hdf⟩
    refine ⟨e.symm d, ?_, ?_⟩
    · apply (M.reindexVertEquiv e).injective
      rw [M.reindexVertEquiv_vertOf, Equiv.apply_symm_apply]; exact hdv
    · apply (M.reindexFaceEquiv e).injective
      rw [M.reindexFaceEquiv_faceOf, Equiv.apply_symm_apply]; exact hdf
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨e d, M.reindexVertEquiv_vertOf e d, M.reindexFaceEquiv_faceOf e d⟩

private theorem isDeg3Slice_reindex_left {D₁ D₂ D : Type} [Fintype D₁] [Fintype D₂]
    [Fintype D] {M₁ : PolyhedralMap D₁} {M : PolyhedralMap D} (e : D₁ ≃ D₂)
    (hslice : IsDeg3Slice M₁.dual M.dual) :
    IsDeg3Slice (M₁.reindex e).dual M.dual := by
  rw [isDeg3Slice_def] at hslice ⊢
  rcases hslice with ⟨w, g, U, cut, eF, eV, hg_inj, hg_ne, hU_inj, hw_inc, hgU_inc,
    hinc_some, hinc_none⟩
  let fEqv : M₁.dual.Vert ≃ (M₁.reindex e).dual.Vert := M₁.reindexFaceEquiv e
  let vEqv : M₁.dual.Face ≃ (M₁.reindex e).dual.Face :=
    M₁.dualFaceEquiv.trans ((M₁.reindexVertEquiv e).trans (M₁.reindex e).dualFaceEquiv.symm)
  have hinc_eq : ∀ (x : M₁.dual.Vert) (y : M₁.dual.Face),
      (M₁.reindex e).dual.Incident (fEqv x) (vEqv y) ↔ M₁.dual.Incident x y := fun x y ↦ by
    rw [(M₁.reindex e).dual_incident_iff (fEqv x) (vEqv y), M₁.dual_incident_iff x y]
    change (M₁.reindex e).Incident
      ((M₁.reindex e).dualFaceEquiv ((M₁.reindex e).dualFaceEquiv.symm
        (M₁.reindexVertEquiv e (M₁.dualFaceEquiv y)))) (M₁.reindexFaceEquiv e x) ↔ _
    rw [Equiv.apply_symm_apply]
    exact M₁.reindex_incident_iff e (M₁.dualFaceEquiv y) x
  let eSub : {z : M₁.dual.Vert // z ≠ w} ≃ {z : (M₁.reindex e).dual.Vert // z ≠ fEqv w} :=
    { toFun := fun z ↦ ⟨fEqv z.val, fun h ↦ z.property (fEqv.injective h)⟩
      invFun := fun z ↦ ⟨fEqv.symm z.val, fun h ↦
        z.property ((fEqv.apply_symm_apply z.val).symm.trans (congrArg fEqv h))⟩
      left_inv := fun z ↦ Subtype.ext (fEqv.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (fEqv.apply_symm_apply z.val) }
  let eF' : M.dual.Face ≃ Option (M₁.reindex e).dual.Face := eF.trans (Equiv.optionCongr vEqv)
  let eV' : M.dual.Vert ≃
      {z : (M₁.reindex e).dual.Vert // z ≠ fEqv w} ⊕ {i : Fin 3 // cut i = true} :=
    eV.trans (Equiv.sumCongr eSub (Equiv.refl _))
  refine ⟨fEqv w, fun i ↦ fEqv (g i), fun i ↦ vEqv (U i), cut, eF', eV',
    fEqv.injective.comp hg_inj, fun i h ↦ hg_ne i (fEqv.injective h),
    vEqv.injective.comp hU_inj, ?_, ?_, ?_, ?_⟩
  · intro y
    have hy : y = vEqv (vEqv.symm y) := (vEqv.apply_symm_apply y).symm
    rw [hy, hinc_eq, hw_inc]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by rw [hj]⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, vEqv.injective hj⟩⟩
  · intro i j; rw [hinc_eq, hgU_inc]
  · intro x y
    have hsym : eF'.symm (some y) = eF.symm (some (vEqv.symm y)) := rfl
    rw [hsym, hinc_some]
    cases hx : eV x with
    | inl z =>
      have hx' : eV' x = Sum.inl (eSub z) := by simp [eV', hx]
      rw [hx']
      have hy : y = vEqv (vEqv.symm y) := (vEqv.apply_symm_apply y).symm
      conv_rhs => rw [hy]
      exact (hinc_eq z.val (vEqv.symm y)).symm
    | inr i =>
      have hx' : eV' x = Sum.inr i := by simp [eV', hx]
      rw [hx']
      exact ⟨fun ⟨j, hji, hj⟩ ↦
          ⟨j, hji, (vEqv.apply_symm_apply y).symm.trans (congrArg vEqv hj)⟩,
        fun ⟨j, hji, hj⟩ ↦
          ⟨j, hji, by rw [hj, Equiv.symm_apply_apply]⟩⟩
  · intro x
    have hsym : eF'.symm none = eF.symm none := rfl
    rw [hsym, hinc_none]
    cases hx : eV x with
    | inl z =>
      have hx' : eV' x = Sum.inl (eSub z) := by simp [eV', hx]
      rw [hx']
      exact ⟨fun ⟨i, hc, hzg⟩ ↦ ⟨i, hc, by simp [eSub, hzg]⟩,
        fun ⟨i, hc, hzg⟩ ↦ ⟨i, hc, fEqv.injective hzg⟩⟩
    | inr i =>
      have hx' : eV' x = Sum.inr i := by simp [eV', hx]
      rw [hx']

/-! ### 3. Unified Dart-Reuse Degree-3 Reduction -/

/-- Unified dart-reuse degree-$3$ vertex reduction on the subtype `{e : D // deg3Keep M d₀ e}`. -/
private theorem reduceDeg3_unified {D : Type} [Fintype D] [DecidableEq D] (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D) (d₀ : D) (hdeg : M.degree (M.vertOf d₀) = 3) :
    ∃ (_ : Fintype {e : D // deg3Keep M d₀ e})
      (M' : PolyhedralMap {e : D // deg3Keep M d₀ e})
      (eV : M'.Vert ≃ {z : M.Vert // z ≠ M.vertOf d₀})
      (eF : M'.Face ≃ Option {F : M.Face //
        ∀ i : Fin 3, deg3Cut M d₀ i = true → F ≠ M.faceOf (deg3Dart M d₀ i)}),
      (∀ i : Fin 3, deg3Cut M d₀ i = true ↔ M.faceSize (M.faceOf (deg3Dart M d₀ i)) = 3) ∧
      IsDeg3Slice M'.dual M.dual ∧
      (∀ (e : {e : D // deg3Keep M d₀ e}) (i : Fin 3), e.val = deg3Dart M d₀ i →
        (M'.inv e).val = deg3Opp M d₀ (i + 1) ∧
        (eV (M'.vertOf e)).val = M.vertOf (deg3Opp M d₀ i) ∧
        eF (M'.faceOf e) = none) ∧
      (∀ (e : {e : D // deg3Keep M d₀ e}) (i : Fin 3), e.val = deg3Opp M d₀ (i + 1) →
        (M'.inv e).val = deg3Dart M d₀ i ∧
        (eV (M'.vertOf e)).val = M.vertOf (deg3Opp M d₀ (i + 1)) ∧
        (∃ hF, eF (M'.faceOf e) = some ⟨M.faceOf (deg3Dart M d₀ i), hF⟩)) ∧
      (∀ (e : {e : D // deg3Keep M d₀ e}),
        (∀ i : Fin 3, e.val ≠ deg3Dart M d₀ i ∧ e.val ≠ deg3Opp M d₀ i) →
        (M'.inv e).val = M.inv e.val ∧
        (eV (M'.vertOf e)).val = M.vertOf e.val ∧
        ((∀ i : Fin 3, deg3Cut M d₀ i = false) →
          ∃ hF, eF (M'.faceOf e) = some ⟨M.faceOf e.val, hF⟩)) := by
  classical
  let D' := {e : D // deg3Keep M d₀ e}
  let v : M.Vert := M.vertOf d₀
  let d : Fin 3 → D := deg3Dart M d₀
  let a : Fin 3 → D := deg3Opp M d₀
  let x : Fin 3 → D := deg3Prev M d₀
  let y : Fin 3 → D := deg3Next M d₀
  let u : Fin 3 → M.Vert := fun i ↦ M.vertOf (a i)
  let F : Fin 3 → M.Face := fun i ↦ M.faceOf (d i)
  let cut : Fin 3 → Bool := deg3Cut M d₀
  let rot' : Perm D' := deg3Rot M d₀ hdeg
  let inv' : Perm D' := deg3Inv M d₀ hdeg
  let t : Fin 3 → D' := deg3TriDart M d₀ hdeg
  have ht_val : ∀ i : Fin 3,
      (t i).val = if deg3Cut M d₀ i = false then d i else x i := fun i ↦ by
    change (if h : deg3Cut M d₀ i = false then (⟨d i, _⟩ : D') else ⟨x i, _⟩).val = _
    split_ifs <;> rfl
  let eV : dartVert rot' ≃ {z : M.Vert // z ≠ v} := deg3VertEquiv M d₀ hdeg
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  have hinv'_invol : Function.Involutive inv' := fun e ↦
    Subtype.ext (deg3InvFun_involutive M d₀ hdeg e.val)
  have hinv'_ne : ∀ e : D', inv' e ≠ e := fun e h ↦
    deg3InvFun_ne_self M d₀ hdeg e.val (congrArg Subtype.val h)
  have hvc3' : (dartGraph rot' inv').IsVertexConnected 3 :=
    deg3_vertexConnected_three M d₀ h12 hdeg
  have hpretrans' :
      MulAction.IsPretransitive (Subgroup.closure ({rot', inv'} : Set (Perm D'))) D' :=
    pretransitive_of_connected_dartGraph hinv'_invol (hvc3'.connected (by decide))
  -- Exact face cycles of `faceRot' := inv' * rot'` and Euler characteristic
  let faceRot' : Perm D' := inv' * rot'
  have hfr'_t : ∀ i : Fin 3, faceRot' (t i) = t (i + 2) := fun i ↦ by
    apply Subtype.ext
    change deg3InvFun M d₀ (deg3RotFun M d₀ (t i).val) = (t (i + 2)).val
    rw [ht_val i, ht_val (i + 2)]
    split_ifs with hc1 hc2 hc2
    · rw [deg3RotFun_dart M d₀ hdeg]; simp only [hc2, ↓reduceIte]
      have := deg3InvFun_opp M d₀ hdeg (i + 2); rwa [fin3_add2_add1] at this
    · have hc2' : deg3Cut M d₀ (i + 2) = true := Bool.eq_true_of_not_eq_false hc2
      rw [deg3RotFun_dart M d₀ hdeg]; simp only [hc2', Bool.true_eq_false, ↓reduceIte]
      have ho : ∀ j : Fin 3, y i ≠ d j ∧ y i ≠ a j := fun j ↦
        ⟨(deg3Dart_ne_next M d₀ j i).symm, (deg3Opp_ne_next M d₀ hdeg j i).symm⟩
      rw [deg3InvFun_other M d₀ (y i) ho]
      have hinv := (deg3Cut_iff_inv M d₀ (i + 2)).mp hc2'
      rw [fin3_add2_add1] at hinv
      change M.inv (deg3Next M d₀ i) = deg3Prev M d₀ (i + 2)
      rw [← hinv, M.inv_inv]
    · have hc1' : deg3Cut M d₀ i = true := Bool.eq_true_of_not_eq_false hc1
      rw [deg3RotFun_prev M d₀ hdeg]; simp only [hc1', hc2, Bool.true_eq_false, ↓reduceIte]
      have := deg3InvFun_opp M d₀ hdeg (i + 2); rwa [fin3_add2_add1] at this
    · have hc1' : deg3Cut M d₀ i = true := Bool.eq_true_of_not_eq_false hc1
      have hc2' : deg3Cut M d₀ (i + 2) = true := Bool.eq_true_of_not_eq_false hc2
      rw [deg3RotFun_prev M d₀ hdeg]; simp only [hc1', hc2', Bool.true_eq_false, ↓reduceIte]
      have ho : ∀ j : Fin 3, y i ≠ d j ∧ y i ≠ a j := fun j ↦
        ⟨(deg3Dart_ne_next M d₀ j i).symm, (deg3Opp_ne_next M d₀ hdeg j i).symm⟩
      rw [deg3InvFun_other M d₀ (y i) ho]
      have hinv := (deg3Cut_iff_inv M d₀ (i + 2)).mp hc2'
      rw [fin3_add2_add1] at hinv
      change M.inv (deg3Next M d₀ i) = deg3Prev M d₀ (i + 2)
      rw [← hinv, M.inv_inv]
  have hfr'_x_uncut : ∀ i : Fin 3, deg3Cut M d₀ i = false →
      (faceRot' ⟨x i, deg3Keep_prev M d₀ hdeg i⟩).val = a (i + 1) := fun i hci ↦ by
    change deg3InvFun M d₀ (deg3RotFun M d₀ (x i)) = a (i + 1)
    rw [deg3RotFun_prev M d₀ hdeg]; simp only [hci, ↓reduceIte]
    exact deg3InvFun_dart M d₀ hdeg i
  have hfr'_other : ∀ e : D', (∀ i : Fin 3, e.val ≠ d i ∧ e.val ≠ x i) →
      (faceRot' e).val = M.faceRot e.val := fun e ho ↦ by
    change deg3InvFun M d₀ (deg3RotFun M d₀ e.val) = M.inv (M.rot e.val)
    by_cases ha' : ∃ i : Fin 3, e.val = a i
    · rcases ha' with ⟨i, hi⟩
      rw [hi, deg3RotFun_opp M d₀ hdeg]
      have hoy : ∀ j : Fin 3, y i ≠ d j ∧ y i ≠ a j := fun j ↦
        ⟨(deg3Dart_ne_next M d₀ j i).symm, (deg3Opp_ne_next M d₀ hdeg j i).symm⟩
      rw [deg3InvFun_other M d₀ (y i) hoy]; rfl
    · have ho' : ∀ i : Fin 3, e.val ≠ x i ∧ e.val ≠ d i ∧ e.val ≠ a i := fun i ↦
        ⟨(ho i).2, (ho i).1, fun h ↦ ha' ⟨i, h⟩⟩
      rw [deg3RotFun_other M d₀ e.val ho']
      have hor : ∀ i : Fin 3, M.rot e.val ≠ d i ∧ M.rot e.val ≠ a i := fun i ↦
        ⟨fun h ↦ (ho (i + 2)).1
            (M.rot.injective (h.trans (by rw [deg3Dart_rot M d₀ hdeg, fin3_add2_add1]))),
         fun h ↦ (ho i).2 (M.rot.injective (h.trans (by
           change a i = M.rot (M.rot⁻¹ (a i)); simp)))⟩
      exact deg3InvFun_other M d₀ (M.rot e.val) hor
  let KeptFace := {f : M.Face // ∀ i : Fin 3, cut i = true → f ≠ F i}
  have hnot_t_kept : ∀ e : D', (∀ i : Fin 3, e ≠ t i) →
      ∀ i : Fin 3, cut i = true → M.faceOf e.val ≠ F i := fun e hnt i hci hEq ↦ by
    have hci' : deg3Cut M d₀ i = true := hci
    have hfa : M.faceRot (a (i + 1)) = x i := of_decide_eq_true hci'
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.faceOf_eq_iff.mp hEq.symm)
    have h3 : ∀ m : ℕ, (M.faceRot ^ m) (d i) = d i ∨
        (M.faceRot ^ m) (d i) = a (i + 1) ∨ (M.faceRot ^ m) (d i) = x i := fun m ↦ by
      induction m with
      | zero => left; rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h | h
        · right; left; rw [h]; exact deg3Dart_faceRot M d₀ hdeg i
        · right; right; rw [h, hfa]
        · left; rw [h]; exact deg3Prev_faceRot M d₀ i
    rcases h3 k with h | h | h
    · exact (e.property i hci').1 (hk.symm.trans h)
    · exact (e.property i hci').2 (hk.symm.trans h)
    · apply hnt i; apply Subtype.ext
      rw [ht_val i]; simp only [hci', Bool.true_eq_false, ↓reduceIte]
      exact hk.symm.trans h
  let πF : D' → Option KeptFace := fun e ↦
    if h : ∃ i : Fin 3, e = t i then none
    else some ⟨M.faceOf e.val, hnot_t_kept e fun i hi ↦ h ⟨i, hi⟩⟩
  have hπF_t : ∀ i : Fin 3, πF (t i) = none := fun i ↦ by
    dsimp only [πF]; simp only [dite_eq_left_iff]; intro h; exact absurd ⟨i, rfl⟩ h
  have hπF_nt : ∀ (e : D') (h : ∀ i : Fin 3, e ≠ t i),
      πF e = some ⟨M.faceOf e.val, hnot_t_kept e h⟩ := fun e h ↦ by
    dsimp only [πF]; split_ifs with h'
    · rcases h' with ⟨i, hi⟩; exact absurd hi (h i)
    · rfl
  have hπF_rot : ∀ e : D', πF (faceRot' e) = πF e := fun e ↦ by
    by_cases ht' : ∃ i : Fin 3, e = t i
    · rcases ht' with ⟨i, rfl⟩; rw [hfr'_t, hπF_t, hπF_t]
    · have hnt : ∀ i : Fin 3, e ≠ t i := fun i h ↦ ht' ⟨i, h⟩
      have hnt_fr : ∀ i : Fin 3, faceRot' e ≠ t i := fun i h ↦
        hnt (i + 1) (faceRot'.injective (h.trans (by rw [hfr'_t, fin3_add1_add2])))
      rw [hπF_nt e hnt, hπF_nt (faceRot' e) hnt_fr]
      congr 1; apply Subtype.ext
      change M.faceOf (faceRot' e).val = M.faceOf e.val
      by_cases hx' : ∃ i : Fin 3, e.val = x i
      · rcases hx' with ⟨i, hi⟩
        have hci : deg3Cut M d₀ i = false := by
          cases hc : deg3Cut M d₀ i
          · rfl
          · exfalso; apply hnt i; apply Subtype.ext
            rw [ht_val i]; simp only [hc, Bool.true_eq_false, ↓reduceIte]; exact hi
        have he_eq : e = ⟨x i, deg3Keep_prev M d₀ hdeg i⟩ := Subtype.ext hi
        rw [he_eq, hfr'_x_uncut i hci, deg3Opp_faceOf M d₀ hdeg i, deg3Prev_faceOf M d₀ i]
      · have ho : ∀ i : Fin 3, e.val ≠ d i ∧ e.val ≠ x i := fun i ↦
          ⟨fun h ↦ by
              cases hc : deg3Cut M d₀ i
              · apply hnt i; apply Subtype.ext
                rw [ht_val i]; simp only [hc, ↓reduceIte]; exact h
              · exact (e.property i hc).1 h,
           fun h ↦ hx' ⟨i, h⟩⟩
        rw [hfr'_other e ho, M.faceOf_faceRot]
  have hπF_surj : Function.Surjective πF := fun o ↦ by
    cases o with
    | none => exact ⟨t 0, hπF_t 0⟩
    | some f =>
      obtain ⟨e, he⟩ := Quotient.exists_rep f.val
      have he' : M.faceOf e = f.val := he
      by_cases hFi : ∃ i : Fin 3, f.val = F i
      · rcases hFi with ⟨i, hfi⟩
        have hci : deg3Cut M d₀ i = false := by
          cases hc : deg3Cut M d₀ i
          · rfl
          · exact absurd hfi (f.property i hc)
        have hnt : ∀ j : Fin 3,
            (⟨x i, deg3Keep_prev M d₀ hdeg i⟩ : D') ≠ t j := fun j h ↦ by
          have h1 := congrArg Subtype.val h; rw [ht_val j] at h1
          split_ifs at h1 with hcj
          · exact (deg3Dart_ne_prev M d₀ j i).symm h1
          · have hij := deg3Prev_injective M d₀ hdeg h1; subst hij; exact hcj hci
        refine ⟨⟨x i, deg3Keep_prev M d₀ hdeg i⟩, ?_⟩
        rw [hπF_nt _ hnt]; congr 1; apply Subtype.ext
        exact (deg3Prev_faceOf M d₀ i).trans hfi.symm
      · have hnd : ∀ i : Fin 3, e ≠ d i := fun i h ↦ hFi ⟨i, he'.symm.trans (by rw [h])⟩
        have hna : ∀ i : Fin 3, e ≠ a i := fun i h ↦ by
          have h1 : M.faceOf (deg3Opp M d₀ i) = F (i + 2) := by
            have := deg3Opp_faceOf M d₀ hdeg (i + 2); rwa [fin3_add2_add1] at this
          exact hFi ⟨i + 2, he'.symm.trans (by rw [h]; exact h1)⟩
        have hnx : ∀ i : Fin 3, e ≠ x i := fun i h ↦
          hFi ⟨i, he'.symm.trans (by rw [h, deg3Prev_faceOf M d₀ i])⟩
        let e' : D' := ⟨e, deg3Keep_other M d₀ e fun i ↦ ⟨hnd i, hna i⟩⟩
        have hnt : ∀ j : Fin 3, e' ≠ t j := fun j h ↦ by
          have h1 := congrArg Subtype.val h; rw [ht_val j] at h1
          split_ifs at h1
          · exact hnd j h1
          · exact hnx j h1
        refine ⟨e', ?_⟩
        rw [hπF_nt e' hnt]; congr 1; apply Subtype.ext; exact he'
  have hπF_fib : ∀ e₁ e₂ : D', πF e₁ = πF e₂ → faceRot'.SameCycle e₁ e₂ := by
    intro e₁ e₂ hEq
    by_cases ht1 : ∃ i : Fin 3, e₁ = t i
    · rcases ht1 with ⟨i, rfl⟩
      rw [hπF_t] at hEq
      have ht2 : ∃ j : Fin 3, e₂ = t j := by
        by_contra h
        rw [hπF_nt e₂ fun j hj ↦ h ⟨j, hj⟩] at hEq; cases hEq
      rcases ht2 with ⟨j, rfl⟩
      rcases fin3_cases3 i j with rfl | rfl | rfl
      · exact .rfl
      · exact ⟨2, by
          change faceRot' (faceRot' (t i)) = t (i + 1)
          rw [hfr'_t, hfr'_t]; congr 1; fin_cases i <;> decide⟩
      · exact ⟨1, by change faceRot' (t i) = t (i + 2); exact hfr'_t i⟩
    · have hnt1 : ∀ i : Fin 3, e₁ ≠ t i := fun i h ↦ ht1 ⟨i, h⟩
      have hnt2 : ∀ i : Fin 3, e₂ ≠ t i := fun i h ↦ by
        rw [hπF_nt e₁ hnt1, h, hπF_t] at hEq; cases hEq
      rw [hπF_nt e₁ hnt1, hπF_nt e₂ hnt2] at hEq
      have hfEq : M.faceOf e₁.val = M.faceOf e₂.val :=
        congrArg Subtype.val (Option.some.inj hEq)
      by_cases hFi : ∃ i : Fin 3, M.faceOf e₁.val = F i
      · rcases hFi with ⟨i, hfi⟩
        have hci : deg3Cut M d₀ i = false := by
          cases hc : deg3Cut M d₀ i
          · rfl
          · exact absurd hfi (hnot_t_kept e₁ hnt1 i hc)
        have hreach_a : ∀ e : D', (∀ j : Fin 3, e ≠ t j) → M.faceOf e.val = F i →
            faceRot'.SameCycle ⟨a (i + 1), deg3Keep_opp M d₀ hdeg i hci⟩ e :=
          fun e hnte hfe ↦ by
          have hsc : M.faceRot.SameCycle (a (i + 1)) e.val :=
            M.faceOf_eq_iff.mp ((deg3Opp_faceOf M d₀ hdeg i).trans hfe.symm)
          obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
          let P : ℕ → Prop := fun m ↦ (M.faceRot ^ m) (a (i + 1)) = e.val
          have hP : ∃ m, P m := ⟨k, hk⟩
          let m₀ := Nat.find hP
          have hm₀ : (M.faceRot ^ m₀) (a (i + 1)) = e.val := Nat.find_spec hP
          have hstep : ∀ n ≤ m₀,
              ((faceRot' ^ n) ⟨a (i + 1), deg3Keep_opp M d₀ hdeg i hci⟩).val =
                (M.faceRot ^ n) (a (i + 1)) := by
            intro n hn
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
              have hprev := ih (Nat.le_of_lt hn)
              have hcur_F : M.faceOf ((M.faceRot ^ n) (a (i + 1))) = F i := by
                have : M.faceRot.SameCycle (a (i + 1)) ((M.faceRot ^ n) (a (i + 1))) :=
                  sameCycle_iff_exists_nat_pow.mpr ⟨n, rfl⟩
                exact (M.faceOf_eq_iff.mpr this.symm).trans (deg3Opp_faceOf M d₀ hdeg i)
              have hne_d : (M.faceRot ^ n) (a (i + 1)) ≠ d i := fun hEq' ↦ by
                have h1 : (M.faceRot ^ (n + 1)) (a (i + 1)) = a (i + 1) := by
                  rw [pow_succ', Perm.mul_apply, hEq']; exact deg3Dart_faceRot M d₀ hdeg i
                have hlt : m₀ - (n + 1) < m₀ := by omega
                have hsh : (M.faceRot ^ (m₀ - (n + 1))) (a (i + 1)) = e.val := by
                  rw [← h1, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hn, hm₀]
                exact Nat.find_min hP hlt hsh
              have hne_x : (M.faceRot ^ n) (a (i + 1)) ≠ x i := fun hEq' ↦ by
                have h1 : (M.faceRot ^ (n + 1)) (a (i + 1)) = d i := by
                  rw [pow_succ', Perm.mul_apply, hEq']; exact deg3Prev_faceRot M d₀ i
                by_cases hnm : n + 1 = m₀
                · apply hnte i; apply Subtype.ext
                  rw [ht_val i]; simp only [hci, ↓reduceIte]
                  rw [← hm₀, ← hnm, h1]
                · have h2 : (M.faceRot ^ (n + 2)) (a (i + 1)) = a (i + 1) := by
                    rw [pow_succ', Perm.mul_apply, h1]; exact deg3Dart_faceRot M d₀ hdeg i
                  have hle2 : n + 2 ≤ m₀ := by omega
                  have hlt : m₀ - (n + 2) < m₀ := by omega
                  have hsh : (M.faceRot ^ (m₀ - (n + 2))) (a (i + 1)) = e.val := by
                    rw [← h2, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle2, hm₀]
                  exact Nat.find_min hP hlt hsh
              have ho : ∀ j : Fin 3,
                  ((faceRot' ^ n) ⟨a (i + 1), deg3Keep_opp M d₀ hdeg i hci⟩).val ≠ d j ∧
                  ((faceRot' ^ n) ⟨a (i + 1), deg3Keep_opp M d₀ hdeg i hci⟩).val ≠ x j :=
                fun j ↦ by
                rw [hprev]
                refine ⟨fun h ↦ by
                    have hij := deg3Face_injective M d₀ hdeg (hcur_F.symm.trans (by rw [h]))
                    subst hij; exact hne_d h,
                  fun h ↦ by
                    have hij := deg3Face_injective M d₀ hdeg
                      (hcur_F.symm.trans (by rw [h, deg3Prev_faceOf M d₀ j]))
                    subst hij; exact hne_x h⟩
              change (faceRot' ((faceRot' ^ n) _)).val = M.faceRot ((M.faceRot ^ n) (a (i + 1)))
              rw [hfr'_other _ ho, hprev]
          exact sameCycle_iff_exists_nat_pow.mpr
            ⟨m₀, Subtype.ext ((hstep m₀ le_rfl).trans hm₀)⟩
        exact (hreach_a e₁ hnt1 hfi).symm.trans (hreach_a e₂ hnt2 (hfEq.symm.trans hfi))
      · obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.faceOf_eq_iff.mp hfEq)
        have hpow : ∀ n : ℕ, ((faceRot' ^ n) e₁).val = (M.faceRot ^ n) e₁.val := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
            have hcur_F : M.faceOf ((M.faceRot ^ n) e₁.val) = M.faceOf e₁.val := by
              have : M.faceRot.SameCycle e₁.val ((M.faceRot ^ n) e₁.val) :=
                sameCycle_iff_exists_nat_pow.mpr ⟨n, rfl⟩
              exact M.faceOf_eq_iff.mpr this.symm
            have ho : ∀ j : Fin 3,
                ((faceRot' ^ n) e₁).val ≠ d j ∧ ((faceRot' ^ n) e₁).val ≠ x j := fun j ↦ by
              rw [ih]
              exact ⟨fun h ↦ hFi ⟨j, hcur_F.symm.trans (by rw [h])⟩,
                fun h ↦ hFi ⟨j, hcur_F.symm.trans (by rw [h, deg3Prev_faceOf M d₀ j])⟩⟩
            change (faceRot' ((faceRot' ^ n) e₁)).val = M.faceRot ((M.faceRot ^ n) e₁.val)
            rw [hfr'_other _ ho, ih]
        exact sameCycle_iff_exists_nat_pow.mpr ⟨k, Subtype.ext ((hpow k).trans hk)⟩
  let eF : dartVert faceRot' ≃ Option KeptFace :=
    dartVertEquivOfMap faceRot' πF hπF_rot hπF_surj hπF_fib
  -- Compute Euler characteristic `dartEulerChar rot' inv' = 2`
  let K : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ cut i = true
  have horb_rot : orbitCount rot' + 1 = orbitCount M.rot := by
    let : Fintype (dartVert rot') := @Fintype.ofFinite _ (Quotient.finite _)
    rw [orbitCount_def, orbitCount_def]
    change Nat.card (dartVert rot') + 1 = Nat.card M.Vert
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr eV, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h4 := M.four_le_natCard_vert; rw [Nat.card_eq_fintype_card] at h4; omega
  have horb_face : orbitCount faceRot' + K.card = orbitCount M.faceRot + 1 := by
    let : Fintype (dartVert faceRot') := @Fintype.ofFinite _ (Quotient.finite _)
    rw [orbitCount_def, orbitCount_def]
    change Nat.card (dartVert faceRot') + K.card = Nat.card M.Face + 1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr eF, Fintype.card_option]
    have hkept_card : Fintype.card KeptFace + K.card = Fintype.card M.Face := by
      have hbad : (Finset.univ.filter fun f : M.Face ↦ ∃ i : Fin 3, cut i = true ∧ f = F i) =
          K.image F := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
        exact ⟨fun ⟨i, hc, hEq⟩ ↦ ⟨i, hc, hEq.symm⟩,
          fun ⟨i, hc, hEq⟩ ↦ ⟨i, hc, hEq.symm⟩⟩
      have hbad_card :
          (Finset.univ.filter fun f : M.Face ↦ ∃ i : Fin 3, cut i = true ∧ f = F i).card =
            K.card := by
        rw [hbad, Finset.card_image_of_injective K (deg3Face_injective M d₀ hdeg)]
      have hcomp : Fintype.card KeptFace =
          Fintype.card {f : M.Face // ¬ ∃ i : Fin 3, cut i = true ∧ f = F i} := by
        refine Fintype.card_congr
          { toFun := fun f ↦ ⟨f.val, fun ⟨i, hci, hEq⟩ ↦ f.property i hci hEq⟩
            invFun := fun f ↦ ⟨f.val, fun i hci hEq ↦ f.property ⟨i, hci, hEq⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
      rw [hcomp, Fintype.card_subtype_compl, Fintype.card_subtype, hbad_card]
      have hle : K.card ≤ Fintype.card M.Face := by
        rw [← hbad_card]; exact Finset.card_le_univ _
      omega
    omega
  have hD'_card : Fintype.card D' + 2 * K.card = Fintype.card D := by
    have hdel : (Finset.univ.filter fun e : D ↦ ¬ deg3Keep M d₀ e) =
        K.biUnion fun i ↦ ({d i, a (i + 1)} : Finset D) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, K,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hnk
        by_contra hall
        apply hnk
        intro i hci
        exact ⟨fun h ↦ hall ⟨i, hci, Or.inl h⟩, fun h ↦ hall ⟨i, hci, Or.inr h⟩⟩
      · rintro ⟨i, hci, rfl | rfl⟩ hk
        · exact (hk i hci).1 rfl
        · exact (hk i hci).2 rfl
    have hdel_card : (Finset.univ.filter fun e : D ↦ ¬ deg3Keep M d₀ e).card = 2 * K.card := by
      rw [hdel, Finset.card_biUnion]
      · have hpair : ∀ i ∈ K, ({d i, a (i + 1)} : Finset D).card = 2 := fun i _ ↦
          Finset.card_pair (deg3Dart_ne_opp M d₀ i (i + 1))
        rw [Finset.sum_congr rfl hpair]; simp [mul_comm]
      · intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        rintro e (rfl | rfl) (h | h)
        · exact hij (deg3Dart_injective M d₀ hdeg h)
        · exact deg3Dart_ne_opp M d₀ i (j + 1) h
        · exact (deg3Dart_ne_opp M d₀ j (i + 1)).symm h
        · have h1 : i + 1 = j + 1 := deg3Opp_injective M d₀ hdeg h
          have := congrArg (· + 2) h1; rw [fin3_add1_add2, fin3_add1_add2] at this
          exact hij this
    have hcomp := Fintype.card_subtype_compl (fun e : D ↦ deg3Keep M d₀ e)
    rw [Fintype.card_subtype, hdel_card] at hcomp
    have hle : Fintype.card {e : D // deg3Keep M d₀ e} ≤ Fintype.card D :=
      Fintype.card_subtype_le _
    change Fintype.card {e : D // deg3Keep M d₀ e} + 2 * K.card = Fintype.card D
    omega
  have horb_inv : orbitCount inv' + K.card = orbitCount M.inv := by
    have h1 := two_mul_orbitCount_of_involutive_ne hinv'_invol hinv'_ne
    have h2 := two_mul_orbitCount_of_involutive_ne M.inv_involutive M.inv_ne_self
    omega
  have hχ' : dartEulerChar rot' inv' = 2 := by
    have hχM : dartEulerChar M.rot M.inv = 2 := M.eulerChar_eq_two
    rw [dartEulerChar_eq_sum_sub_card] at hχM ⊢
    have hfrM : M.inv * M.rot = M.faceRot := rfl
    have hfr' : inv' * rot' = faceRot' := rfl
    rw [hfrM] at hχM; rw [hfr']
    omega
  let M' : PolyhedralMap D' :=
    { rot := rot'
      inv := inv'
      inv_involutive := hinv'_invol
      inv_ne_self := hinv'_ne
      pretransitive := hpretrans'
      eulerChar_eq_two := hχ'
      no_loops := deg3_no_loops M d₀ hdeg
      no_parallel := deg3_no_parallel M d₀ hdeg
      vertexConnected_three := hvc3' }
  -- Prove `IsDeg3Slice M'.dual M.dual`
  have hslice : IsDeg3Slice M'.dual M.dual := by
    rw [isDeg3Slice_def]
    let w : M'.dual.Vert := M'.faceOf (t 0)
    have hw_none : eF w = none := hπF_t 0
    let g : Fin 3 → M'.dual.Vert := fun i ↦ M'.faceOf (inv' (t (i + 1)))
    let U : Fin 3 → M'.dual.Face :=
      fun j ↦ M'.dualFaceEquiv.symm (eV.symm ⟨u j, deg3Nbr_ne_center M d₀ j⟩)
    let cut' : Fin 3 → Bool := fun i ↦ cut (i + 1)
    have hg_not_w : ∀ i : Fin 3, g i ≠ w := fun i h ↦
      M'.dual_no_loops (t (i + 1)) (M'.faceOf_eq_iff.mp (by
        have htw : M'.faceOf (t (i + 1)) = w := eF.injective ((hπF_t (i + 1)).trans hw_none.symm)
        exact htw.trans h.symm))
    have hg_eF : ∀ i : Fin 3,
        eF (g i) = some ⟨if deg3Cut M d₀ (i + 1) = false then F (i + 1)
            else M.faceOf (M.inv (x (i + 1))), fun j hcj hEq ↦ by
          by_cases hci : deg3Cut M d₀ (i + 1) = false
          · simp only [hci, ↓reduceIte] at hEq
            have hij := deg3Face_injective M d₀ hdeg hEq; subst hij
            exact Bool.noConfusion (hcj.symm.trans hci)
          · have hci' : deg3Cut M d₀ (i + 1) = true := Bool.eq_true_of_not_eq_false hci
            simp only [hci', Bool.true_eq_false, ↓reduceIte] at hEq
            have hne : M.faceOf (M.inv (x (i + 1))) ≠ F (i + 1) := fun h ↦
              M.dual_no_loops (x (i + 1))
                (M.faceOf_eq_iff.mp ((deg3Prev_faceOf M d₀ (i + 1)).trans h.symm))
            have hinc_u1 : M.Incident (u (i + 1)) (M.faceOf (M.inv (x (i + 1)))) := by
              have := M.incident_vertOf_faceOf_inv (x (i + 1)); rwa [deg3Prev_vertOf] at this
            have hinc_u2 : M.Incident (u (i + 2)) (M.faceOf (M.inv (x (i + 1)))) := by
              have h1 := (deg3Cut_iff_inv M d₀ (i + 1)).mp hci'
              rw [fin3_add1_add1] at h1
              exact ⟨y (i + 2), deg3Next_vertOf M d₀ (i + 2), congrArg M.faceOf h1.symm⟩
            rcases fin3_cases3 i j with hj | hj | hj
            · rw [hj] at hEq
              have h2 := deg3Nbr_not_incident_oppFace M d₀ hdeg (i + 2)
              rw [fin3_add2_add1] at h2
              have hinc' : M.Incident (u (i + 2)) (F i) := hEq ▸ hinc_u2
              exact h2 hinc'
            · rw [hj] at hEq; exact hne hEq
            · rw [hj] at hEq
              have h2 := deg3Nbr_not_incident_oppFace M d₀ hdeg (i + 1)
              rw [fin3_add1_add1] at h2
              have hinc' : M.Incident (u (i + 1)) (F (i + 2)) := hEq ▸ hinc_u1
              exact h2 hinc'⟩ := fun i ↦ by
      have hnt : ∀ j : Fin 3, inv' (t (i + 1)) ≠ t j := fun j h ↦
        hg_not_w i (eF.injective (by
          change eF (dartVertMk faceRot' (inv' (t (i + 1)))) = eF w
          rw [h, dartVertEquivOfMap_mk, hπF_t, hw_none]))
      change eF (dartVertMk faceRot' (inv' (t (i + 1)))) = _
      rw [dartVertEquivOfMap_mk, hπF_nt _ hnt]
      congr 1; apply Subtype.ext
      change M.faceOf (deg3InvFun M d₀ (t (i + 1)).val) = _
      rw [ht_val (i + 1)]
      split_ifs with hci
      · change M.faceOf (deg3InvFun M d₀ (d (i + 1))) = F (i + 1)
        rw [deg3InvFun_dart M d₀ hdeg, deg3Opp_faceOf M d₀ hdeg]
      · have ho : ∀ j : Fin 3, x (i + 1) ≠ d j ∧ x (i + 1) ≠ a j := fun j ↦
          ⟨(deg3Dart_ne_prev M d₀ j (i + 1)).symm,
           (deg3Opp_ne_prev M d₀ hdeg j (i + 1)).symm⟩
        change M.faceOf (deg3InvFun M d₀ (x (i + 1))) = M.faceOf (M.inv (x (i + 1)))
        rw [deg3InvFun_other M d₀ _ ho]
    have hinc_M'_iff : ∀ (p : {z : M.Vert // z ≠ v}) (z' : {f : M'.dual.Vert // f ≠ w}),
        M'.Incident (eV.symm p) z'.val ↔
          ∃ f : KeptFace, eF z'.val = some f ∧ M.Incident p.val f.val := by
      intro p z'
      have hsome : ∃ f : KeptFace, eF z'.val = some f := by
        cases h : eF z'.val with
        | none => exact absurd (eF.injective (h.trans hw_none.symm)) z'.property
        | some f => exact ⟨f, rfl⟩
      rcases hsome with ⟨f, hf⟩
      constructor
      · rintro ⟨e, hep, hez⟩
        refine ⟨f, hf, ?_⟩
        have hnt : ∀ i : Fin 3, e ≠ t i := fun i h ↦
          z'.property (eF.injective (by
            have h1 : eF (M'.faceOf e) = πF e := rfl
            rw [hez, h, hπF_t] at h1; exact h1.trans hw_none.symm))
        have hfe : M.faceOf e.val = f.val := by
          have h1 : eF (M'.faceOf e) = πF e := rfl
          rw [hez, hf, hπF_nt e hnt] at h1
          exact congrArg Subtype.val (Option.some.inj h1.symm)
        have hnd : ∀ i : Fin 3, e.val ≠ d i := fun i h ↦ by
          cases hc : deg3Cut M d₀ i
          · apply hnt i; apply Subtype.ext
            rw [ht_val i]; simp only [hc, ↓reduceIte]; exact h
          · exact (e.property i hc).1 h
        have hve : M.vertOf e.val = p.val := by
          have h1 : (eV (M'.vertOf e)).val = deg3VertVal M d₀ e.val := rfl
          rw [hep, Equiv.apply_symm_apply] at h1
          rw [deg3VertVal_nd M d₀ e.val hnd] at h1
          exact h1.symm
        exact ⟨e.val, hve, hfe⟩
      · rintro ⟨f', hf', ⟨e, hep, hef⟩⟩
        have hff : f' = f := Option.some.inj (hf'.symm.trans hf)
        subst hff
        have hnd : ∀ i : Fin 3, e ≠ d i := fun i h ↦
          p.property (hep.symm.trans (h ▸ deg3Dart_vertOf M d₀ i))
        have hkeep_e : deg3Keep M d₀ e := fun i hci ↦
          ⟨hnd i, fun h ↦ f'.property i hci (hef.symm.trans (by rw [h, deg3Opp_faceOf M d₀ hdeg]))⟩
        let e' : D' := ⟨e, hkeep_e⟩
        have hnt : ∀ i : Fin 3, e' ≠ t i := fun i h ↦ by
          have h1 := congrArg Subtype.val h; rw [ht_val i] at h1
          split_ifs at h1 with hci
          · exact hnd i h1
          · have hci' : deg3Cut M d₀ i = true := by
              cases hc : deg3Cut M d₀ i
              · exact absurd hc hci
              · rfl
            change e = x i at h1
            exact f'.property i hci' (hef.symm.trans (by rw [h1, deg3Prev_faceOf M d₀ i]))
        refine ⟨e', ?_, ?_⟩
        · apply eV.injective; rw [Equiv.apply_symm_apply]
          apply Subtype.ext; change deg3VertVal M d₀ e = p.val
          rw [deg3VertVal_nd M d₀ e hnd]; exact hep
        · apply eF.injective
          change πF e' = eF z'.val
          rw [hπF_nt e' hnt, hf']
          congr 1; apply Subtype.ext; exact hef
    have hgU_inc : ∀ i j : Fin 3, M'.dual.Incident (g i) (U j) ↔ i ≠ j := fun i j ↦ by
      rw [M'.dual_incident_iff]; dsimp only [U]; rw [Equiv.apply_symm_apply]
      constructor
      · intro hI hij; subst hij
        obtain ⟨f, hf, hMI⟩ :=
          (hinc_M'_iff ⟨u i, deg3Nbr_ne_center M d₀ i⟩ ⟨g i, hg_not_w i⟩).mp hI
        have hfEq := Option.some.inj (hf.symm.trans (hg_eF i))
        have hval : f.val = if deg3Cut M d₀ (i + 1) = false then F (i + 1)
            else M.faceOf (M.inv (x (i + 1))) := congrArg Subtype.val hfEq
        rw [hval] at hMI
        split_ifs at hMI with hci
        · exact deg3Nbr_not_incident_oppFace M d₀ hdeg i hMI
        · have hci' : deg3Cut M d₀ (i + 1) = true := by
            cases hc : deg3Cut M d₀ (i + 1)
            · exact absurd hc hci
            · rfl
          exact deg3Nbr_not_incident_outerFace M d₀ h12 hdeg i hci' hMI
      · intro hij
        rcases fin3_cases3 i j with rfl | rfl | rfl
        · exact absurd rfl hij
        · have h1 := M'.incident_vertOf_faceOf_inv (t (i + 1))
          have hv1 : M'.vertOf (t (i + 1)) =
              eV.symm ⟨u (i + 1), deg3Nbr_ne_center M d₀ (i + 1)⟩ :=
            eV.injective (by
              rw [Equiv.apply_symm_apply]; exact Subtype.ext (deg3TriDart_vert M d₀ hdeg (i + 1)))
          rwa [hv1] at h1
        · have hv2 : M'.vertOf (inv' (t (i + 1))) =
              eV.symm ⟨u (i + 2), deg3Nbr_ne_center M d₀ (i + 2)⟩ :=
            eV.injective (by
              rw [Equiv.apply_symm_apply]; apply Subtype.ext
              have := deg3TriDart_inv_vert M d₀ hdeg (i + 1); rwa [fin3_add1_add1] at this)
          exact ⟨inv' (t (i + 1)), hv2, rfl⟩
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      have h1 : M'.dual.Incident (g i) (U i) := by
        rw [hij, hgU_inc]; exact Ne.symm hne
      exact (hgU_inc i i).mp h1 rfl
    have hU_inj : Function.Injective U := fun i j hij ↦
      deg3Nbr_injective M d₀ hdeg
        (congrArg Subtype.val (eV.symm.injective (M'.dualFaceEquiv.symm.injective hij)))
    have hw_inc : ∀ y : M'.dual.Face, M'.dual.Incident w y ↔ ∃ j : Fin 3, y = U j :=
      fun y ↦ by
      rw [M'.dual_incident_iff]
      constructor
      · rintro ⟨e, hey, hew⟩
        have ht' : ∃ j : Fin 3, e = t j := by
          by_contra h
          have h1 : eF (M'.faceOf e) = πF e := rfl
          rw [hew, hw_none, hπF_nt e fun j hj ↦ h ⟨j, hj⟩] at h1
          cases h1
        rcases ht' with ⟨j, rfl⟩
        refine ⟨j, M'.dualFaceEquiv.injective ?_⟩
        dsimp only [U]; rw [Equiv.apply_symm_apply, ← hey]
        exact eV.injective (by
          rw [Equiv.apply_symm_apply]; exact Subtype.ext (deg3TriDart_vert M d₀ hdeg j))
      · rintro ⟨j, rfl⟩
        dsimp only [U]; rw [Equiv.apply_symm_apply]
        refine ⟨t j, eV.injective (by
            rw [Equiv.apply_symm_apply]; exact Subtype.ext (deg3TriDart_vert M d₀ hdeg j)),
          eF.injective ((hπF_t j).trans hw_none.symm)⟩
    let eVertOpt : M.Vert ≃ Option {z : M.Vert // z ≠ v} :=
      { toFun := fun z ↦ if h : z = v then none else some ⟨z, h⟩
        invFun := fun o ↦ match o with | none => v | some z => z.val
        left_inv := fun z ↦ by by_cases h : z = v <;> simp [h]
        right_inv := fun o ↦ by cases o with | none => simp | some z => simp [z.property] }
    let eF_s : M.dual.Face ≃ Option M'.dual.Face :=
      M.dualFaceEquiv.trans (eVertOpt.trans (Equiv.optionCongr
        (eV.symm.trans M'.dualFaceEquiv.symm)))
    let eKept : KeptFace ≃ {z : M'.dual.Vert // z ≠ w} :=
      { toFun := fun f ↦ ⟨eF.symm (some f), fun h ↦ by
          have := congrArg eF h; rw [Equiv.apply_symm_apply, hw_none] at this; cases this⟩
        invFun := fun z ↦ match h : eF z.val with
          | none => False.elim (z.property (eF.injective (h.trans hw_none.symm)))
          | some f => f
        left_inv := fun f ↦ by
          dsimp only; split
          · rename_i h; rw [Equiv.apply_symm_apply] at h; cases h
          · rename_i g' h; rw [Equiv.apply_symm_apply] at h; exact Option.some.inj h.symm
        right_inv := fun z ↦ by
          apply Subtype.ext; dsimp only; split
          · rename_i h; exact False.elim (z.property (eF.injective (h.trans hw_none.symm)))
          · rename_i f h; exact eF.injective (by rw [Equiv.apply_symm_apply, h]) }
    let eFaceSplit : M.dual.Vert ≃ KeptFace ⊕ {i : Fin 3 // cut' i = true} :=
      { toFun := fun f ↦
          if h0 : cut 1 = true ∧ f = F 1 then Sum.inr ⟨0, h0.1⟩
          else if h1 : cut 2 = true ∧ f = F 2 then Sum.inr ⟨1, h1.1⟩
          else if h2 : cut 0 = true ∧ f = F 0 then Sum.inr ⟨2, h2.1⟩
          else Sum.inl ⟨f, fun i hci hEq ↦ by
            fin_cases i
            · exact h2 ⟨hci, hEq⟩
            · exact h0 ⟨hci, hEq⟩
            · exact h1 ⟨hci, hEq⟩⟩
        invFun := fun s ↦ match s with
          | Sum.inl f => f.val
          | Sum.inr i => F (i.val + 1)
        left_inv := fun f ↦ by
          dsimp only
          split_ifs with h0 h1 h2
          · exact h0.2.symm
          · exact h1.2.symm
          · exact h2.2.symm
          · rfl
        right_inv := fun s ↦ by
          cases s with
          | inl f =>
            dsimp only
            split_ifs with h0 h1 h2
            · exact absurd h0.2 (f.property 1 h0.1)
            · exact absurd h1.2 (f.property 2 h1.1)
            · exact absurd h2.2 (f.property 0 h2.1)
            · rfl
          | inr i =>
            rcases i with ⟨i, hi⟩
            dsimp only [cut'] at hi
            have hFinj := deg3Face_injective M d₀ hdeg
            match i, hi with
            | 0, hi =>
              dsimp only
              split_ifs with h0 h1 h2 <;> (first | rfl | exact absurd ⟨hi, rfl⟩ h0)
            | 1, hi =>
              dsimp only
              split_ifs with h0 h1 h2 <;>
                (first | rfl | exact absurd (hFinj h0.2) (by decide)
                       | exact absurd ⟨hi, rfl⟩ h1)
            | 2, hi =>
              dsimp only
              split_ifs with h0 h1 h2 <;>
                (first | rfl | exact absurd (hFinj h0.2) (by decide)
                       | exact absurd (hFinj h1.2) (by decide) | exact absurd ⟨hi, rfl⟩ h2) }
    let eV_s : M.dual.Vert ≃ {z : M'.dual.Vert // z ≠ w} ⊕ {i : Fin 3 // cut' i = true} :=
      eFaceSplit.trans (Equiv.sumCongr eKept (Equiv.refl _))
    refine ⟨w, g, U, cut', eF_s, eV_s, hg_inj, hg_not_w, hU_inj, hw_inc, hgU_inc, ?_, ?_⟩
    · intro f y
      rw [M.dual_incident_iff f _]
      have hy_val : M.dualFaceEquiv (eF_s.symm (some y)) = (eV (M'.dualFaceEquiv y)).val := by
        change M.dualFaceEquiv (M.dualFaceEquiv.symm (eVertOpt.symm
          (some (eV (M'.dualFaceEquiv y))))) = _
        rw [Equiv.apply_symm_apply]; rfl
      rw [hy_val]
      cases hf_sp : eFaceSplit f with
      | inl kf =>
        have hv_eq : eV_s f = Sum.inl (eKept kf) := by simp [eV_s, hf_sp]
        rw [hv_eq]; dsimp only; rw [M'.dual_incident_iff (eKept kf).val y]
        have hf_eq : f = kf.val := by
          have := congrArg eFaceSplit.symm hf_sp
          rw [Equiv.symm_apply_apply] at this; exact this
        have hsym := hinc_M'_iff (eV (M'.dualFaceEquiv y)) (eKept kf)
        rw [Equiv.symm_apply_apply] at hsym
        rw [hsym, hf_eq]
        constructor
        · intro hI; exact ⟨kf, by simp [eKept], hI⟩
        · rintro ⟨kf', hkf', hI⟩
          have h1 : kf' = kf := Option.some.inj (hkf'.symm.trans (by simp [eKept]))
          exact h1 ▸ hI
      | inr i =>
        have hv_eq : eV_s f = Sum.inr i := by simp [eV_s, hf_sp]
        rw [hv_eq]
        have hf_eq : f = F (i.val + 1) := by
          have := congrArg eFaceSplit.symm hf_sp
          rw [Equiv.symm_apply_apply] at this; exact this
        rw [hf_eq]
        have hci : cut (i.val + 1) = true := i.property
        have htri_verts : ∀ p : {z : M.Vert // z ≠ v},
            M.Incident p.val (F (i.val + 1)) ↔ ∃ j : Fin 3, j ≠ i.val ∧ p.val = u j := fun p ↦ by
          constructor
          · rintro ⟨e, hep, hef⟩
            have hfa : M.faceRot (a (i.val + 1 + 1)) = x (i.val + 1) := of_decide_eq_true hci
            obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (M.faceOf_eq_iff.mp hef.symm)
            have h3 : ∀ m : ℕ, (M.faceRot ^ m) (d (i.val + 1)) = d (i.val + 1) ∨
                (M.faceRot ^ m) (d (i.val + 1)) = a (i.val + 1 + 1) ∨
                (M.faceRot ^ m) (d (i.val + 1)) = x (i.val + 1) := fun m ↦ by
              induction m with
              | zero => left; rfl
              | succ m ih =>
                rw [pow_succ', Perm.mul_apply]
                rcases ih with h | h | h
                · right; left; rw [h]; exact deg3Dart_faceRot M d₀ hdeg (i.val + 1)
                · right; right; rw [h, hfa]
                · left; rw [h]; exact deg3Prev_faceRot M d₀ (i.val + 1)
            rcases h3 k with h | h | h
            · exact absurd
                (hep.symm.trans ((hk.symm.trans h) ▸ deg3Dart_vertOf M d₀ (i.val + 1))) p.property
            · refine ⟨i.val + 2, (fin3_ne_add2 i.val).symm, ?_⟩
              rw [← hep, ← hk, h, fin3_add1_add1]
            · refine ⟨i.val + 1, (fin3_ne_add1 i.val).symm, ?_⟩
              rw [← hep, ← hk, h, deg3Prev_vertOf]
          · rintro ⟨j, hji, hpj⟩
            rw [hpj]
            rcases fin3_cases3 i.val j with rfl | rfl | rfl
            · exact absurd rfl hji
            · exact ⟨x (i.val + 1),
                deg3Prev_vertOf M d₀ (i.val + 1), deg3Prev_faceOf M d₀ (i.val + 1)⟩
            · exact ⟨a (i.val + 1 + 1),
                by rw [fin3_add1_add1], deg3Opp_faceOf M d₀ hdeg (i.val + 1)⟩
        rw [htri_verts (eV (M'.dualFaceEquiv y))]
        constructor
        · rintro ⟨j, hji, hpj⟩
          refine ⟨j, hji, M'.dualFaceEquiv.injective ?_⟩
          dsimp only [U]; rw [Equiv.apply_symm_apply]
          exact eV.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hpj)
        · rintro ⟨j, hji, rfl⟩
          refine ⟨j, hji, ?_⟩
          dsimp only [U]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro f
      rw [M.dual_incident_iff f _]
      have hnone_val : M.dualFaceEquiv (eF_s.symm none) = v := by
        change M.dualFaceEquiv (M.dualFaceEquiv.symm (eVertOpt.symm none)) = v
        rw [Equiv.apply_symm_apply]; rfl
      rw [hnone_val]
      refine (deg3Center_incident_iff M d₀ hdeg f).trans ?_
      cases hf_sp : eFaceSplit f with
      | inl kf =>
        have hv_eq : eV_s f = Sum.inl (eKept kf) := by simp [eV_s, hf_sp]
        rw [hv_eq]
        have hf_eq : f = kf.val := by
          have := congrArg eFaceSplit.symm hf_sp
          rw [Equiv.symm_apply_apply] at this; exact this
        rw [hf_eq]
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨j + 2, ?_, ?_⟩
          · dsimp only [cut']; rw [fin3_add2_add1]
            cases hc : cut j
            · rfl
            · exact absurd hj (kf.property j hc)
          · apply eF.injective
            have h1 : eF (eKept kf).val = some kf := by simp [eKept]
            rw [h1, hg_eF (j + 2)]
            congr 1; apply Subtype.ext
            have hcj : deg3Cut M d₀ j = false := by
              cases hc : deg3Cut M d₀ j
              · rfl
              · exact absurd hj (kf.property j hc)
            simp [fin3_add2_add1, hcj, hj, F, d]
        · rintro ⟨i, hci, hzg⟩
          have h1 : eF (eKept kf).val = some kf := by simp [eKept]
          rw [hzg, hg_eF i] at h1
          have hval : kf.val = F (i + 1) := by
            have := congrArg Subtype.val (Option.some.inj h1.symm)
            have hci' : deg3Cut M d₀ (i + 1) = false := hci
            simpa [hci'] using this
          exact ⟨i + 1, hval⟩
      | inr i =>
        have hv_eq : eV_s f = Sum.inr i := by simp [eV_s, hf_sp]
        rw [hv_eq]
        have hf_eq : f = F (i.val + 1) := by
          have := congrArg eFaceSplit.symm hf_sp
          rw [Equiv.symm_apply_apply] at this; exact this
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i.val + 1, hf_eq⟩⟩
  refine ⟨inferInstance, M', eV, eF, deg3Cut_iff_faceSize M d₀ hdeg, hslice, ?_, ?_, ?_⟩
  · intro e i hi
    have hci : deg3Cut M d₀ i = false := by
      cases hc : deg3Cut M d₀ i
      · rfl
      · exact absurd hi (e.property i hc).1
    refine ⟨by change deg3InvFun M d₀ e.val = a (i + 1); rw [hi, deg3InvFun_dart M d₀ hdeg],
      by change deg3VertVal M d₀ e.val = u i; rw [hi, deg3VertVal_dart M d₀ hdeg],
      by
        have het : e = t i := Subtype.ext (by
          rw [ht_val i]; simp only [hci, ↓reduceIte]; exact hi)
        rw [het]; exact hπF_t i⟩
  · intro e i hi
    have hci : deg3Cut M d₀ i = false := by
      cases hc : deg3Cut M d₀ i
      · rfl
      · exact absurd hi (e.property i hc).2
    have hnt : ∀ j : Fin 3, e ≠ t j := fun j h ↦ by
      have h1 := congrArg Subtype.val h; rw [ht_val j] at h1
      split_ifs at h1
      · exact (deg3Dart_ne_opp M d₀ j (i + 1)).symm (hi.symm.trans h1)
      · exact deg3Opp_ne_prev M d₀ hdeg (i + 1) j (hi.symm.trans h1)
    refine ⟨by change deg3InvFun M d₀ e.val = d i; rw [hi, deg3InvFun_opp M d₀ hdeg],
      by change deg3VertVal M d₀ e.val = u (i + 1)
         rw [hi, deg3VertVal_nd M d₀ _ (fun j ↦ (deg3Dart_ne_opp M d₀ j (i + 1)).symm)],
      ⟨fun j hcj hEq ↦ by
        have := deg3Face_injective M d₀ hdeg hEq; subst this
        exact Bool.noConfusion (hcj.symm.trans hci), ?_⟩⟩
    change πF e = _
    rw [hπF_nt e hnt]
    congr 1; apply Subtype.ext
    change M.faceOf e.val = M.faceOf (deg3Dart M d₀ i)
    rw [hi, deg3Opp_faceOf M d₀ hdeg]
  · intro e ho
    refine ⟨deg3InvFun_other M d₀ e.val ho,
      by change deg3VertVal M d₀ e.val = M.vertOf e.val
         exact deg3VertVal_nd M d₀ e.val (fun i ↦ (ho i).1),
      fun hall ↦ ?_⟩
    have hnt : ∀ j : Fin 3, e ≠ t j := fun j h ↦ by
      have h1 := congrArg Subtype.val h; rw [ht_val j] at h1
      simp only [hall j, ↓reduceIte] at h1
      exact (ho j).1 h1
    refine ⟨fun j hcj _ ↦ Bool.noConfusion (hcj.symm.trans (hall j)), ?_⟩
    change πF e = _; rw [hπF_nt e hnt]

/-! ### 4. Public Reduction Theorems (Strict and Case 0) -/

/-- **Strict Degree-$3$ Vertex Reduction**: if a degree-$3$ vertex in a polyhedral map `M` with
`12 < Fintype.card D` is incident to at least one triangular face, then there exists a smaller
polyhedral map `M'` (`Fintype.card D' < Fintype.card D`) with `IsDeg3Slice M'.dual M.dual`. -/
theorem exists_deg3_reduction_strict {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D) (d₀ : D) (hdeg : M.degree (M.vertOf d₀) = 3)
    (htri : ∃ i : Fin 3, M.faceSize (M.faceOf ((M.rot ^ i.val) d₀)) = 3) :
    ∃ (D' : Type) (_ : Fintype D') (M' : PolyhedralMap D'),
      Fintype.card D' < Fintype.card D ∧ IsDeg3Slice M'.dual M.dual := by
  classical
  obtain ⟨instD', M', _, _, hcut_fs, hslice, _, _, _⟩ := reduceDeg3_unified M h12 d₀ hdeg
  rcases htri with ⟨i₀, hi₀⟩
  have hci₀ : deg3Cut M d₀ i₀ = true := (hcut_fs i₀).mpr hi₀
  refine ⟨{e : D // deg3Keep M d₀ e}, instD', M', ?_, hslice⟩
  have hnot_keep : ¬ deg3Keep M d₀ (deg3Dart M d₀ i₀) := fun hk ↦ (hk i₀ hci₀).1 rfl
  exact (@Fintype.card_congr _ _ instD' _ (Equiv.refl _)).trans_lt
    (Fintype.card_subtype_lt hnot_keep)

/-- **Case $0$ Degree-$3$ Vertex Reduction**: if a degree-$3$ vertex `v = M.vertOf d₀` in a
polyhedral map `M` with `12 < Fintype.card D` has no incident triangular faces, produces a
`PolyhedralMap D` on the *same* dart type `D` satisfying `IsDeg3Slice M'.dual M.dual`, together
with exact vertex/face equivalences, degree and face-size shifts, and $4$-face neighborhood
correspondences for the Reidemeister-III medial move. -/
theorem exists_deg3_reduction_case0 {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D) (d₀ : D) (hdeg : M.degree (M.vertOf d₀) = 3)
    (hnotri : ∀ i : Fin 3, M.faceSize (M.faceOf ((M.rot ^ i.val) d₀)) ≠ 3) :
    let d : Fin 3 → D := fun i ↦ (M.rot ^ i.val) d₀
    let a : Fin 3 → D := fun i ↦ M.inv (d i)
    let u : Fin 3 → M.Vert := fun i ↦ M.vertOf (a i)
    let F : Fin 3 → M.Face := fun i ↦ M.faceOf (d i)
    ∃ (M' : PolyhedralMap D)
      (eV : M'.Vert ≃ {z : M.Vert // z ≠ M.vertOf d₀})
      (eF : M'.Face ≃ Option M.Face),
      IsDeg3Slice M'.dual M.dual ∧
      (∀ z : {z : M.Vert // z ≠ M.vertOf d₀},
        (∀ i : Fin 3, z.val = u i → M'.degree (eV.symm z) = M.degree z.val + 1) ∧
        ((∀ i : Fin 3, z.val ≠ u i) → M'.degree (eV.symm z) = M.degree z.val)) ∧
      M'.faceSize (eF.symm none) = 3 ∧
      (∀ f : M.Face,
        (∀ i : Fin 3, f = F i → M'.faceSize (eF.symm (some f)) = M.faceSize f - 1) ∧
        ((∀ i : Fin 3, f ≠ F i) → M'.faceSize (eF.symm (some f)) = M.faceSize f)) ∧
      (∀ i : Fin 3,
        M'.inv (d i) = a (i + 1) ∧
        (eV (M'.vertOf (d i))).val = u i ∧
        (eV (M'.vertOf (a (i + 1)))).val = u (i + 1) ∧
        eF (M'.faceOf (d i)) = none ∧
        eF (M'.faceOf (a (i + 1))) = some (F i)) ∧
      (∀ e : D, (∀ i : Fin 3, e ≠ d i ∧ e ≠ a i) →
        M'.inv e = M.inv e ∧
        (eV (M'.vertOf e)).val = M.vertOf e ∧
        eF (M'.faceOf e) = some (M.faceOf e)) := by
  classical
  let d : Fin 3 → D := deg3Dart M d₀
  let a : Fin 3 → D := deg3Opp M d₀
  let u : Fin 3 → M.Vert := fun i ↦ M.vertOf (a i)
  let F : Fin 3 → M.Face := fun i ↦ M.faceOf (d i)
  obtain ⟨instD', M₁, eV₁, eF₁, hcut_fs, hslice₁, hd_prop, ha_prop, ho_prop⟩ :=
    reduceDeg3_unified M h12 d₀ hdeg
  have hall_false : ∀ i : Fin 3, deg3Cut M d₀ i = false := fun i ↦ by
    cases hc : deg3Cut M d₀ i
    · rfl
    · exact absurd ((hcut_fs i).mp hc) (hnotri i)
  have hkeep_all : ∀ e : D, deg3Keep M d₀ e := fun e i hc ↦ by simp [hall_false i] at hc
  let eqD : {e : D // deg3Keep M d₀ e} ≃ D :=
    { toFun := Subtype.val
      invFun := fun e ↦ ⟨e, hkeep_all e⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let eqKept : {f : M.Face // ∀ i : Fin 3, deg3Cut M d₀ i = true → f ≠ F i} ≃ M.Face :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, fun i hc _ ↦ by simp [hall_false i] at hc⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let M' : PolyhedralMap D := @PolyhedralMap.reindex _ _ instD' _ M₁ eqD
  let eV : M'.Vert ≃ {z : M.Vert // z ≠ M.vertOf d₀} :=
    (@PolyhedralMap.reindexVertEquiv _ _ instD' _ M₁ eqD).symm.trans eV₁
  let eF : M'.Face ≃ Option M.Face :=
    (@PolyhedralMap.reindexFaceEquiv _ _ instD' _ M₁ eqD).symm.trans
      (eF₁.trans (Equiv.optionCongr eqKept))
  have hslice : IsDeg3Slice M'.dual M.dual :=
    @isDeg3Slice_reindex_left _ _ _ instD' _ _ M₁ M eqD hslice₁
  have hv_trans : ∀ e : D,
      eV (M'.vertOf e) = eV₁ (M₁.vertOf ⟨e, hkeep_all e⟩) := fun e ↦ by
    change eV₁ ((@PolyhedralMap.reindexVertEquiv _ _ instD' _ M₁ eqD).symm
      ((@PolyhedralMap.reindex _ _ instD' _ M₁ eqD).vertOf (eqD ⟨e, hkeep_all e⟩))) = _
    rw [← @PolyhedralMap.reindexVertEquiv_vertOf _ _ instD' _ M₁ eqD, Equiv.symm_apply_apply]
  have hf_trans : ∀ e : D,
      eF (M'.faceOf e) = Equiv.optionCongr eqKept (eF₁ (M₁.faceOf ⟨e, hkeep_all e⟩)) :=
    fun e ↦ by
      change Equiv.optionCongr eqKept
        (eF₁ ((@PolyhedralMap.reindexFaceEquiv _ _ instD' _ M₁ eqD).symm
          ((@PolyhedralMap.reindex _ _ instD' _ M₁ eqD).faceOf (eqD ⟨e, hkeep_all e⟩)))) = _
      rw [← @PolyhedralMap.reindexFaceEquiv_faceOf _ _ instD' _ M₁ eqD, Equiv.symm_apply_apply]
  have hd_M' : ∀ i : Fin 3,
      M'.inv (d i) = a (i + 1) ∧
      (eV (M'.vertOf (d i))).val = u i ∧
      eF (M'.faceOf (d i)) = none := fun i ↦ by
    have hp := hd_prop ⟨d i, hkeep_all (d i)⟩ i rfl
    exact ⟨hp.1, by rw [hv_trans]; exact hp.2.1, by rw [hf_trans, hp.2.2]; rfl⟩
  have ha_M' : ∀ i : Fin 3,
      M'.inv (a (i + 1)) = d i ∧
      (eV (M'.vertOf (a (i + 1)))).val = u (i + 1) ∧
      eF (M'.faceOf (a (i + 1))) = some (F i) := fun i ↦ by
    have hp := ha_prop ⟨a (i + 1), hkeep_all (a (i + 1))⟩ i rfl
    rcases hp.2.2 with ⟨_, hF_eq⟩
    exact ⟨hp.1, by rw [hv_trans]; exact hp.2.1, by rw [hf_trans, hF_eq]; rfl⟩
  have ho_M' : ∀ e : D, (∀ i : Fin 3, e ≠ d i ∧ e ≠ a i) →
      M'.inv e = M.inv e ∧
      (eV (M'.vertOf e)).val = M.vertOf e ∧
      eF (M'.faceOf e) = some (M.faceOf e) := fun e ho ↦ by
    have hp := ho_prop ⟨e, hkeep_all e⟩ ho
    rcases hp.2.2 hall_false with ⟨_, hF_eq⟩
    exact ⟨hp.1, by rw [hv_trans]; exact hp.2.1, by rw [hf_trans, hF_eq]; rfl⟩
  have hd_inj : Function.Injective d := deg3Dart_injective M d₀ hdeg
  have hu_inj : Function.Injective u := deg3Nbr_injective M d₀ hdeg
  have hF_inj : Function.Injective F := deg3Face_injective M d₀ hdeg
  have hval_eV : ∀ e : D, (eV (M'.vertOf e)).val =
      if e = d 0 then u 0 else if e = d 1 then u 1 else if e = d 2 then u 2 else M.vertOf e := by
    intro e
    by_cases hd' : ∃ i : Fin 3, e = d i
    · rcases hd' with ⟨i, rfl⟩
      rw [(hd_M' i).2.1]; fin_cases i <;> simp [hd_inj.ne]
    · by_cases ha' : ∃ i : Fin 3, e = a (i + 1)
      · rcases ha' with ⟨i, rfl⟩
        have h0 : a (i + 1) ≠ d 0 := (deg3Dart_ne_opp M d₀ 0 (i + 1)).symm
        have h1 : a (i + 1) ≠ d 1 := (deg3Dart_ne_opp M d₀ 1 (i + 1)).symm
        have h2 : a (i + 1) ≠ d 2 := (deg3Dart_ne_opp M d₀ 2 (i + 1)).symm
        rw [(ha_M' i).2.1]; simp only [h0, h1, h2, ↓reduceIte]; rfl
      · have ho : ∀ i : Fin 3, e ≠ d i ∧ e ≠ a i := fun i ↦
          ⟨fun h ↦ hd' ⟨i, h⟩, fun h ↦ ha' ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
        rw [(ho_M' e ho).2.1]; simp [(ho 0).1, (ho 1).1, (ho 2).1]
  have hdeg_M' : ∀ z : {z : M.Vert // z ≠ M.vertOf d₀},
      (∀ i : Fin 3, z.val = u i → M'.degree (eV.symm z) = M.degree z.val + 1) ∧
      ((∀ i : Fin 3, z.val ≠ u i) → M'.degree (eV.symm z) = M.degree z.val) := fun z ↦ by
    have hmem_iff : ∀ e : D, M'.vertOf e = eV.symm z ↔ (eV (M'.vertOf e)).val = z.val := fun e ↦
      ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply],
       fun h ↦ eV.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h)⟩
    constructor
    · intro i hi
      rw [M'.degree_def, M.degree_def]
      have hset : {e : D | M'.vertOf e = eV.symm z} =
          insert (d i) {e : D | M.vertOf e = z.val} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hmem_iff, hval_eV]
        by_cases hde : ∃ j : Fin 3, e = d j
        · rcases hde with ⟨j, rfl⟩
          have hne_m : M.vertOf (d j) ≠ z.val := fun h ↦
            z.property (h.symm.trans (deg3Dart_vertOf M d₀ j))
          have hval_j : (if d j = d 0 then u 0 else if d j = d 1 then u 1
              else if d j = d 2 then u 2 else M.vertOf (d j)) = u j := by
            fin_cases j <;> simp [hd_inj.ne]
          rw [hval_j, hi]
          exact ⟨fun h ↦ Or.inl (by rw [hu_inj h]),
            fun h ↦ h.elim (fun h' ↦ by rw [hd_inj h'])
              (fun h' ↦ absurd h' (by rwa [hi] at hne_m))⟩
        · have hnd : ∀ j : Fin 3, e ≠ d j := fun j h ↦ hde ⟨j, h⟩
          simp [hnd 0, hnd 1, hnd 2, hnd i]
      have hnot : d i ∉ {e : D | M.vertOf e = z.val} := fun h ↦
        z.property (h.symm.trans (deg3Dart_vertOf M d₀ i))
      rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    · intro hnu
      rw [M'.degree_def, M.degree_def]
      have hset : {e : D | M'.vertOf e = eV.symm z} = {e : D | M.vertOf e = z.val} := by
        ext e
        simp only [Set.mem_ofPred_eq, hmem_iff, hval_eV]
        by_cases hde : ∃ j : Fin 3, e = d j
        · rcases hde with ⟨j, rfl⟩
          have hval_j : (if d j = d 0 then u 0 else if d j = d 1 then u 1
              else if d j = d 2 then u 2 else M.vertOf (d j)) = u j := by
            fin_cases j <;> simp [hd_inj.ne]
          rw [hval_j]
          exact ⟨fun h ↦ absurd h.symm (hnu j),
            fun h ↦ absurd (h.symm.trans (deg3Dart_vertOf M d₀ j)) z.property⟩
        · have hnd : ∀ j : Fin 3, e ≠ d j := fun j h ↦ hde ⟨j, h⟩
          simp [hnd 0, hnd 1, hnd 2]
      rw [hset]
  have hval_eF : ∀ e : D, eF (M'.faceOf e) =
      if e = d 0 ∨ e = d 1 ∨ e = d 2 then none else some (M.faceOf e) := fun e ↦ by
    by_cases hd' : ∃ i : Fin 3, e = d i
    · rcases hd' with ⟨i, rfl⟩
      rw [(hd_M' i).2.2]; fin_cases i <;> simp
    · by_cases ha' : ∃ i : Fin 3, e = a (i + 1)
      · rcases ha' with ⟨i, rfl⟩
        have h0 : a (i + 1) ≠ d 0 := (deg3Dart_ne_opp M d₀ 0 (i + 1)).symm
        have h1 : a (i + 1) ≠ d 1 := (deg3Dart_ne_opp M d₀ 1 (i + 1)).symm
        have h2 : a (i + 1) ≠ d 2 := (deg3Dart_ne_opp M d₀ 2 (i + 1)).symm
        rw [(ha_M' i).2.2, deg3Opp_faceOf M d₀ hdeg i]
        simp only [h0, h1, h2, or_self, ↓reduceIte]; rfl
      · have ho : ∀ i : Fin 3, e ≠ d i ∧ e ≠ a i := fun i ↦
          ⟨fun h ↦ hd' ⟨i, h⟩, fun h ↦ ha' ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
        rw [(ho_M' e ho).2.2]; simp [(ho 0).1, (ho 1).1, (ho 2).1]
  have hfs_none : M'.faceSize (eF.symm none) = 3 := by
    rw [M'.faceSize_def]
    have hset : {e : D | M'.faceOf e = eF.symm none} = ({d 0, d 1, d 2} : Set D) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 := congrArg eF h; rw [Equiv.apply_symm_apply, hval_eF] at h1
        by_contra hnot; simp [hnot] at h1
      · intro h
        apply eF.injective; rw [Equiv.apply_symm_apply, hval_eF]; simp [h]
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hd_inj.ne]
    · simp [hd_inj.ne]
  have hfs_some : ∀ f : M.Face,
      (∀ i : Fin 3, f = F i → M'.faceSize (eF.symm (some f)) = M.faceSize f - 1) ∧
      ((∀ i : Fin 3, f ≠ F i) → M'.faceSize (eF.symm (some f)) = M.faceSize f) := fun f ↦ by
    have hmem_iff : ∀ e : D, M'.faceOf e = eF.symm (some f) ↔
        (∀ i : Fin 3, e ≠ d i) ∧ M.faceOf e = f := fun e ↦ by
      constructor
      · intro h
        have h1 := congrArg eF h; rw [Equiv.apply_symm_apply, hval_eF] at h1
        by_cases hd' : e = d 0 ∨ e = d 1 ∨ e = d 2
        · simp only [hd', ↓reduceIte] at h1; cases h1
        · simp only [hd', ↓reduceIte] at h1
          push Not at hd'
          refine ⟨fun i ↦ by fin_cases i <;> tauto, Option.some.inj h1⟩
      · rintro ⟨hnd, hef⟩
        apply eF.injective; rw [Equiv.apply_symm_apply, hval_eF]
        have hnot : ¬ (e = d 0 ∨ e = d 1 ∨ e = d 2) := by
          push Not; exact ⟨hnd 0, hnd 1, hnd 2⟩
        simp [hnot, hef]
    constructor
    · rintro i rfl
      rw [M'.faceSize_def, M.faceSize_def]
      have hset : {e : D | M.faceOf e = F i} =
          insert (d i) {e : D | M'.faceOf e = eF.symm (some (F i))} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, hmem_iff]
        constructor
        · intro hef
          by_cases hde : ∃ j : Fin 3, e = d j
          · rcases hde with ⟨j, rfl⟩; left; rw [hF_inj hef]
          · right; exact ⟨fun j h ↦ hde ⟨j, h⟩, hef⟩
        · rintro (rfl | ⟨_, hef⟩)
          · rfl
          · exact hef
      have hnot : d i ∉ {e : D | M'.faceOf e = eF.symm (some (F i))} := fun h ↦
        ((hmem_iff (d i)).mp h).1 i rfl
      rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]; omega
    · intro hnF
      rw [M'.faceSize_def, M.faceSize_def]
      have hset : {e : D | M'.faceOf e = eF.symm (some f)} = {e : D | M.faceOf e = f} := by
        ext e
        simp only [Set.mem_ofPred_eq, hmem_iff]
        exact ⟨fun h ↦ h.2,
          fun hef ↦ ⟨fun i h ↦ hnF i (hef.symm.trans (by rw [h])), hef⟩⟩
      rw [hset]
  exact ⟨M', eV, eF, hslice, hdeg_M', hfs_none, hfs_some,
    fun i ↦ ⟨(hd_M' i).1, (hd_M' i).2.1, (ha_M' i).2.1,
      (hd_M' i).2.2, (ha_M' i).2.2⟩, ho_M'⟩

end PolyhedralReduction

end SimpleGraph
