module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Geometry.Group.WordMetric
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Computability.MyhillNerode

import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Regularity of the Geodesic Language in Word-Hyperbolic Groups (Cannon's Theorem)

This module proves Cannon's regular geodesic language theorem under standard Lean axioms via
cone-type finiteness in Rips-hyperbolic Cayley graphs:

1. **Word-length and Cayley Rips-hyperbolicity bridges**:
   - `Group.Generators.wordLength_eq_cayleyWordLength_symmUnit` identifies Mathlib's
     `Group.Generators.wordLength` with `Group.cayleyWordLength (Group.symmUnit (Set.range P.val))`.
   - `Group.Generators.isRipsHyperbolic_mulCayley` upgrades `TauCeti.IsWordHyperbolicGroup G`
     with a finite generating family `P : Group.Generators G ι` to combinatorial Rips
     hyperbolicity `P.mulCayley.IsRipsHyperbolic`.
2. **All-geodesics language and Cannon's theorem**:
   - `Group.Generators.geodesicLanguage` defines `{w : List (ι × Bool) | P.IsGeodesic w}`.
   - `Group.Generators.isRegular_geodesicLanguage_of_isRipsHyperbolic` proves via Myhill–Nerode
     and `R = 2 * δ + 1` ball-restricted distance-difference cone types that
     `P.geodesicLanguage.IsRegular` whenever `[Finite ι]` and `P.mulCayley.IsRipsHyperbolic`.
   - `Group.Generators.exists_isRegular_geodesicLanguage_of_isWordHyperbolicGroup` derives the full
     surjective regular geodesic language statement for any `TauCeti.IsWordHyperbolicGroup G`.

## Main declarations

* `Group.Generators.wordLength_eq_cayleyWordLength_symmUnit`
* `Group.Generators.isRipsHyperbolic_mulCayley`
* `Group.Generators.geodesicLanguage`, `Group.Generators.geodesicLanguage_def`,
  `Group.Generators.mem_geodesicLanguage`, `Group.Generators.nil_mem_geodesicLanguage`,
  `Group.Generators.wordProd_image_geodesicLanguage`
* `Group.Generators.isRegular_geodesicLanguage_of_isRipsHyperbolic`
* `Group.Generators.exists_isRegular_geodesicLanguage_of_isWordHyperbolicGroup`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Group.Generators

section WordMetricAndRipsBridge

variable {G : Type u} {ι : Type v} [Group G]

/-- Mathlib's `P.wordLength g` agrees unconditionally with
`Group.cayleyWordLength (Group.symmUnit (Set.range P.val)) g`. -/
theorem wordLength_eq_cayleyWordLength_symmUnit (P : Group.Generators G ι) (g : G) :
    P.wordLength g = Group.cayleyWordLength (Group.symmUnit (Set.range P.val)) g := by
  rw [P.wordLength_eq_groupWordLength g, Group.wordLength_def,
    Group.cayleyWordLength_eq_setWordLength]

private lemma isGromovHyperbolic_of_equiv_dist_eq {X Y : Type*}
    (mX : MetricSpace X) (mY : MetricSpace Y) (e : X ≃ Y)
    (he : ∀ x₁ x₂ : X, @dist X mX.toDist x₁ x₂ = @dist Y mY.toDist (e x₁) (e x₂))
    (hX : @Metric.IsGromovHyperbolic X mX.toPseudoMetricSpace) :
    @Metric.IsGromovHyperbolic Y mY.toPseudoMetricSpace := by
  let _ := mX
  let _ := mY
  let iso : X ≃ᵢ Y :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ (he a b).symm }
  exact iso.isGromovHyperbolic_iff.mp hX

/-- For a word-hyperbolic group `G` and any finite generating family `P : Group.Generators G ι`,
the Cayley graph `P.mulCayley` is combinatorially Rips hyperbolic. -/
theorem isRipsHyperbolic_mulCayley (hG : TauCeti.IsWordHyperbolicGroup G) [Finite ι]
    (P : Group.Generators G ι) : P.mulCayley.IsRipsHyperbolic := by
  let S : Set G := Group.symmUnit (Set.range P.val)
  have hS : Group.IsFiniteSymmGenSet S :=
    Group.isFiniteSymmGenSet_symmUnit (Set.finite_range P.val) P.closure_eq_top
  have hGromS : @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace :=
    hG.isGromovHyperbolic hS
  have hconn : P.mulCayley.Connected := P.connected_mulCayley
  have hGromC : @Metric.IsGromovHyperbolic G hconn.metricSpace.toPseudoMetricSpace :=
    isGromovHyperbolic_of_equiv_dist_eq hS.wordMetricSpace hconn.metricSpace (Equiv.refl G)
      (fun x y ↦ by
        rw [hS.wordMetricSpace_dist, hconn.metricSpace_dist_eq, Group.cayleyWordDist_def]
        simp only [Equiv.refl_apply, P.dist_mulCayley x y,
          wordLength_eq_cayleyWordLength_symmUnit P (x⁻¹ * y)]
        rfl)
      hGromS
  exact hconn.isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGromC

end WordMetricAndRipsBridge

section GeodesicLanguageAPI

variable {G : Type u} {ι : Type v} [Group G]

/-- The formal language of all `P`-geodesic signed words in `(ι × Bool)*`. -/
@[expose]
def geodesicLanguage (P : Group.Generators G ι) : Language (ι × Bool) :=
  {w : List (ι × Bool) | P.IsGeodesic w}

/-- Definitional unfolding of `Group.Generators.geodesicLanguage`. -/
theorem geodesicLanguage_def (P : Group.Generators G ι) :
    P.geodesicLanguage = {w : List (ι × Bool) | P.IsGeodesic w} := rfl

/-- Characterization of membership in `Group.Generators.geodesicLanguage`. -/
@[simp, grind =]
theorem mem_geodesicLanguage {P : Group.Generators G ι} {w : List (ι × Bool)} :
    w ∈ P.geodesicLanguage ↔ P.IsGeodesic w := Iff.rfl

/-- The empty word belongs to `P.geodesicLanguage`. -/
theorem nil_mem_geodesicLanguage (P : Group.Generators G ι) :
    [] ∈ P.geodesicLanguage := by
  simp [IsGeodesic]

/-- `P.wordProd` maps `P.geodesicLanguage` surjectively onto `G`. -/
theorem wordProd_image_geodesicLanguage (P : Group.Generators G ι) :
    P.wordProd '' P.geodesicLanguage = Set.univ := by
  ext g
  exact ⟨fun _ ↦ trivial, fun _ ↦ P.exists_isGeodesic g⟩

end GeodesicLanguageAPI

section ConeTypesProof

private lemma wordLength_mul_sub_mem_Icc {G : Type u} {ι : Type v} [Group G]
    (P : Group.Generators G ι) {R : ℕ} (g h : G) (hh : h ∈ P.closedWordBall R) :
    (P.wordLength (g * h) : ℤ) - (P.wordLength g : ℤ) ∈ Set.Icc (-(R : ℤ)) (R : ℤ) := by
  have hR : P.wordLength h ≤ R := hh
  have h1 : P.wordLength (g * h) ≤ P.wordLength g + P.wordLength h := P.wordLength_mul_le g h
  have h2 : P.wordLength g ≤ P.wordLength (g * h) + P.wordLength h := by
    calc
      P.wordLength g = P.wordLength ((g * h) * h⁻¹) := by simp
      _ ≤ P.wordLength (g * h) + P.wordLength h⁻¹ := P.wordLength_mul_le _ _
      _ = P.wordLength (g * h) + P.wordLength h := by rw [P.wordLength_inv]
  exact ⟨by omega, by omega⟩

private noncomputable def geodesicWalkOfWord {G : Type u} {ι : Type v} [Group G]
    (P : Group.Generators G ι) (x : G) {z : List (ι × Bool)} (hz : P.IsGeodesic z) :
    P.mulCayley.Walk x (x * P.wordProd z) :=
  let vs : List G := (List.range (z.length + 1)).map (P.wordVertex x z)
  have hne : vs ≠ [] := by simp [vs]
  have hchain : vs.IsChain P.mulCayley.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [vs, List.length_map, List.length_range] at hi
    simp only [vs, List.getElem_map, List.getElem_range]
    exact hz.mulCayley_adj_wordVertex_succ (by omega)
  have hhead : vs.head hne = x := by
    rw [List.head_eq_getElem_zero]
    simp [vs]
  have hlast : vs.getLast hne = x * P.wordProd z := by
    rw [List.getLast_eq_getElem]
    simp [vs]
  (SimpleGraph.Walk.ofSupport vs hne hchain).copy hhead hlast

private lemma isGeodesic_geodesicWalkOfWord {G : Type u} {ι : Type v} [Group G]
    (P : Group.Generators G ι) (x : G) {z : List (ι × Bool)} (hz : P.IsGeodesic z) :
    (geodesicWalkOfWord P x hz).IsGeodesic := by
  dsimp only [geodesicWalkOfWord]
  rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.length_ofSupport, List.length_map, List.length_range, Nat.add_sub_cancel,
    P.dist_mulCayley, inv_mul_cancel_left, hz.eq]

private lemma wordVertex_mem_support_geodesicWalkOfWord {G : Type u} {ι : Type v} [Group G]
    (P : Group.Generators G ι) (x : G) {z : List (ι × Bool)} (hz : P.IsGeodesic z)
    {k : ℕ} (hk : k ≤ z.length) :
    P.wordVertex x z k ∈ (geodesicWalkOfWord P x hz).support := by
  dsimp only [geodesicWalkOfWord]
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

private lemma dist_add_dist_eq_of_mem_support {V : Type*} {Γ : SimpleGraph V}
    {u v : V} {p : Γ.Walk u v} (hp : p.IsGeodesic) {w : V} (hw : w ∈ p.support) :
    Γ.dist u w + Γ.dist w v = Γ.dist u v := by
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi_le : i ≤ p.length := by
    have hlen := p.length_support
    omega
  rw [← p.getVert_eq_support_getElem hi_le]
  have h₁ := hp.dist_getVert (Nat.zero_le i) hi_le
  have h₂ := hp.dist_getVert hi_le le_rfl
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length,
    Nat.sub_zero] at h₁ h₂
  have hlen : p.length = Γ.dist u v := hp
  omega

private lemma wordLength_ge_of_coneState_eq {G : Type u} {ι : Type v} [Group G]
    (P : Group.Generators G ι) {δ : ℕ} (hδ : P.mulCayley.IsRipsHyperbolicWith δ)
    {u₁ u₂ z : List (ι × Bool)}
    (hu₁ : P.IsGeodesic u₁) (hu₂ : P.IsGeodesic u₂)
    (hdiff : ∀ h ∈ P.closedWordBall (2 * δ + 1),
      (P.wordLength (P.wordProd u₁ * h) : ℤ) - P.wordLength (P.wordProd u₁) =
        (P.wordLength (P.wordProd u₂ * h) : ℤ) - P.wordLength (P.wordProd u₂))
    (hz₁ : P.IsGeodesic (u₁ ++ z)) :
    P.IsGeodesic (u₂ ++ z) := by
  set R : ℕ := 2 * δ + 1
  set g₁ : G := P.wordProd u₁
  set g₂ : G := P.wordProd u₂
  have hz : P.IsGeodesic z := hz₁.of_append_right
  have hz₁_len : P.wordLength (g₁ * P.wordProd z) = u₁.length + z.length := by
    simpa [g₁, P.wordProd_append, List.length_append] using hz₁.eq
  have hge : P.wordLength g₂ + z.length ≤ P.wordLength (g₂ * P.wordProd z) := by
    by_cases hzR : z.length ≤ R
    · have hh : P.wordProd z ∈ P.closedWordBall R := (P.wordLength_wordProd_le z).trans hzR
      have hd := hdiff (P.wordProd z) hh
      have hu₁_len : P.wordLength g₁ = u₁.length := hu₁.eq
      omega
    · have hδ1_le : δ + 1 ≤ z.length := by omega
      let u₀ : List (ι × Bool) := z.take (δ + 1)
      have hu₀_len : u₀.length = δ + 1 := by
        simp [u₀, Nat.min_eq_left hδ1_le]
      have hu₀_ball : P.wordProd u₀ ∈ P.closedWordBall R := by
        have h1 : P.wordLength (P.wordProd u₀) ≤ u₀.length := P.wordLength_wordProd_le u₀
        have h2 : u₀.length ≤ R := by omega
        exact h1.trans h2
      have hsplit : (u₁ ++ u₀) ++ z.drop (δ + 1) = u₁ ++ z := by
        rw [List.append_assoc, List.take_append_drop]
      have hu₁₀ : P.IsGeodesic (u₁ ++ u₀) :=
        IsGeodesic.of_append_left (hsplit ▸ hz₁)
      have hu₁₀_len : P.wordLength (g₁ * P.wordProd u₀) = u₁.length + (δ + 1) := by
        simpa [g₁, hu₀_len, P.wordProd_append, List.length_append] using hu₁₀.eq
      have hp_ball := hdiff (P.wordProd u₀) hu₀_ball
      have hu₁_len : P.wordLength g₁ = u₁.length := hu₁.eq
      let p : G := g₂ * P.wordProd u₀
      have hp_len : P.wordLength p = P.wordLength g₂ + δ + 1 := by
        change P.wordLength (g₂ * P.wordProd u₀) = P.wordLength g₂ + δ + 1
        omega
      let p₁ := geodesicWalkOfWord P g₂ hz
      let p₂ := hδ.connected.geodesicWalk g₂ 1
      let p₃ := hδ.connected.geodesicWalk 1 (g₂ * P.wordProd z)
      have hp₁_geo : p₁.IsGeodesic := isGeodesic_geodesicWalkOfWord P g₂ hz
      have hp₂_geo : p₂.IsGeodesic := hδ.connected.isGeodesic_geodesicWalk g₂ 1
      have hp₃_geo : p₃.IsGeodesic := hδ.connected.isGeodesic_geodesicWalk 1 (g₂ * P.wordProd z)
      have hp_mem : p ∈ p₁.support := by
        simpa [p, P.wordVertex_def, u₀] using
          wordVertex_mem_support_geodesicWalkOfWord P g₂ hz hδ1_le
      obtain ⟨q, hq_mem, hdpq⟩ := hδ.2 hp₁_geo hp₂_geo hp₃_geo p hp_mem
      have hdpq_len : P.wordLength (p⁻¹ * q) ≤ δ := by
        simpa [P.dist_mulCayley] using hdpq
      rcases hq_mem with hq₂ | hq₃
      · have hsum := dist_add_dist_eq_of_mem_support hp₂_geo hq₂
        simp only [P.dist_mulCayley, mul_one, P.wordLength_inv] at hsum
        have hp_tri : P.wordLength p ≤ P.wordLength q + P.wordLength (q⁻¹ * p) := by
          have heq : p = q * (q⁻¹ * p) := by group
          calc
            P.wordLength p = P.wordLength (q * (q⁻¹ * p)) := by rw [← heq]
            _ ≤ P.wordLength q + P.wordLength (q⁻¹ * p) := P.wordLength_mul_le _ _
        have hqp_len : P.wordLength (q⁻¹ * p) = P.wordLength (p⁻¹ * q) := by
          have heq : q⁻¹ * p = (p⁻¹ * q)⁻¹ := by group
          rw [heq, P.wordLength_inv]
        omega
      · have hsum := dist_add_dist_eq_of_mem_support hp₃_geo hq₃
        simp only [P.dist_mulCayley, inv_one, one_mul] at hsum
        let h : G := g₂⁻¹ * q
        have hq_eq : q = g₂ * h := by simp [h]
        have hh_ball : h ∈ P.closedWordBall R := by
          have htri := hδ.connected.dist_triangle (u := g₂) (v := p) (w := q)
          have hd_g₂p : P.mulCayley.dist g₂ p ≤ δ + 1 := by
            rw [P.dist_mulCayley]
            have heq : g₂⁻¹ * p = P.wordProd u₀ := by simp [p]
            rw [heq, ← hu₀_len]
            exact P.wordLength_wordProd_le u₀
          have hd_g₂q : P.mulCayley.dist g₂ q = P.wordLength h := by
            rw [P.dist_mulCayley]
          change P.wordLength h ≤ R
          omega
        have hd_h := hdiff h hh_ball
        have htri₁ : P.wordLength (g₁ * P.wordProd z) ≤
            P.wordLength (g₁ * h) + P.wordLength (h⁻¹ * P.wordProd z) := by
          have heq : g₁ * P.wordProd z = (g₁ * h) * (h⁻¹ * P.wordProd z) := by group
          calc
            P.wordLength (g₁ * P.wordProd z) =
                P.wordLength ((g₁ * h) * (h⁻¹ * P.wordProd z)) := by rw [← heq]
            _ ≤ P.wordLength (g₁ * h) + P.wordLength (h⁻¹ * P.wordProd z) :=
                P.wordLength_mul_le _ _
        have hsum' : P.wordLength (g₂ * h) + P.wordLength (h⁻¹ * P.wordProd z) =
            P.wordLength (g₂ * P.wordProd z) := by
          have heq : (g₂ * h)⁻¹ * (g₂ * P.wordProd z) = h⁻¹ * P.wordProd z := by group
          rw [hq_eq, heq] at hsum
          exact hsum
        have hu₁_len : P.wordLength g₁ = u₁.length := hu₁.eq
        omega
  have hle : P.wordLength (P.wordProd (u₂ ++ z)) ≤ (u₂ ++ z).length :=
    P.wordLength_wordProd_le (u₂ ++ z)
  have hu₂_len : P.wordLength g₂ = u₂.length := hu₂.eq
  have hge' : u₂.length + z.length ≤ P.wordLength (P.wordProd u₂ * P.wordProd z) := by
    simpa [g₂, hu₂_len] using hge
  change P.wordLength (P.wordProd (u₂ ++ z)) = (u₂ ++ z).length
  rw [P.wordProd_append, List.length_append] at hle ⊢
  omega

/-- **Cannon's Regular Geodesic Language Theorem (Rips-hyperbolic Cayley form)**: if `ι` is
finite and `P.mulCayley` is combinatorially Rips hyperbolic, then `P.geodesicLanguage` is regular.
-/
theorem isRegular_geodesicLanguage_of_isRipsHyperbolic {G : Type u} {ι : Type v}
    [Group G] [Finite ι] (P : Group.Generators G ι) (hRips : P.mulCayley.IsRipsHyperbolic) :
    P.geodesicLanguage.IsRegular := by
  classical
  obtain ⟨δ, hδ⟩ := hRips
  let R : ℕ := 2 * δ + 1
  let ball := {h : G // h ∈ P.closedWordBall R}
  have _ : Finite ball := (P.finite_closedWordBall R).to_subtype
  have _ : Finite (Set.Icc (-(R : ℤ)) (R : ℤ)) := (Set.finite_Icc (-(R : ℤ)) (R : ℤ)).to_subtype
  let coneState : List (ι × Bool) → Option (ball → Set.Icc (-(R : ℤ)) (R : ℤ)) := fun u ↦
    if P.IsGeodesic u then
      some fun h ↦ ⟨(P.wordLength (P.wordProd u * h.val) : ℤ) - P.wordLength (P.wordProd u),
        wordLength_mul_sub_mem_Icc P (P.wordProd u) h.val h.property⟩
    else none
  have hcone_eq : ∀ u₁ u₂ : List (ι × Bool),
      coneState u₁ = coneState u₂ →
      P.geodesicLanguage.leftQuotient u₁ = P.geodesicLanguage.leftQuotient u₂ := by
    have hsub : ∀ {u₁ u₂ : List (ι × Bool)}, coneState u₁ = coneState u₂ →
        ∀ z ∈ P.geodesicLanguage.leftQuotient u₁, z ∈ P.geodesicLanguage.leftQuotient u₂ := by
      intro u₁ u₂ hc z hz
      simp only [Language.mem_leftQuotient, mem_geodesicLanguage] at hz ⊢
      have hu₁ : P.IsGeodesic u₁ := hz.of_append_left
      by_cases hu₂ : P.IsGeodesic u₂
      · have hdiff : ∀ h ∈ P.closedWordBall R,
            (P.wordLength (P.wordProd u₁ * h) : ℤ) - P.wordLength (P.wordProd u₁) =
              (P.wordLength (P.wordProd u₂ * h) : ℤ) - P.wordLength (P.wordProd u₂) := by
          intro h hh
          have hc' := hc
          simp only [coneState, hu₁, ↓reduceIte, hu₂, Option.some.injEq] at hc'
          exact congrArg (fun φ : ball → Set.Icc (-(R : ℤ)) (R : ℤ) ↦ (φ ⟨h, hh⟩).val) hc'
        exact wordLength_ge_of_coneState_eq P hδ hu₁ hu₂ hdiff hz
      · simp [coneState, hu₁, hu₂] at hc
    intro u₁ u₂ hc
    exact Language.ext fun z ↦ ⟨fun hz ↦ hsub hc z hz, fun hz ↦ hsub hc.symm z hz⟩
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  let rep : Set.range coneState → Language (ι × Bool) :=
    fun s ↦ P.geodesicLanguage.leftQuotient s.property.choose
  have hrange : Set.range P.geodesicLanguage.leftQuotient ⊆ Set.range rep := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨coneState u, ⟨u, rfl⟩⟩, ?_⟩
    exact hcone_eq _ u (Exists.choose_spec (⟨u, rfl⟩ : ∃ v, coneState v = coneState u))
  exact (Set.finite_range rep).subset hrange

/-- **Cannon's Regular Geodesic Language Theorem** for word-hyperbolic groups under standard Lean
axioms: for every word-hyperbolic group `G` and every finite generating family
`P : Group.Generators G ι`, there exists a regular language `Q : Language (ι × Bool)` of
`P`-geodesic words surjecting onto `G`. -/
theorem exists_isRegular_geodesicLanguage_of_isWordHyperbolicGroup {G : Type u} {ι : Type v}
    [Group G] (hG : TauCeti.IsWordHyperbolicGroup G) [Finite ι] (P : Group.Generators G ι) :
    ∃ Q : Language (ι × Bool),
      Q.IsRegular ∧ (∀ w ∈ Q, P.IsGeodesic w) ∧ P.wordProd '' Q = Set.univ :=
  ⟨P.geodesicLanguage,
   isRegular_geodesicLanguage_of_isRipsHyperbolic P (isRipsHyperbolic_mulCayley hG P),
   fun _ hw ↦ hw,
   wordProd_image_geodesicLanguage P⟩

end ConeTypesProof

end Group.Generators
