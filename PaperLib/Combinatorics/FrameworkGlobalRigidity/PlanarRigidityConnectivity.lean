module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarLaman

import Mathlib.Data.Finset.Max

/-!
# Planar Rigidity Circuits, Glueing, and Jackson–Jordán Connectivity

Pure-formalization under standard Lean axioms of:
* Glueing of generically $2$-rigid subgraphs along $\ge 2$ common vertices
  (`SimpleGraph.isRigidOn_union_of_card_inter_ge_two`),
* Combinatorial characterization of planar rigidity circuits ($\mathcal{R}_2$-circuits),
* Generic $2$-rigidity of $\mathcal{R}_2$-connected graphs
  (`SimpleGraph.isRigidOn_edgeVertices_of_isRigidityConnected`), and
* Jackson–Jordán Theorem 3.2: every $3$-connected redundantly $2$-rigid graph is
  $\mathcal{R}_2$-connected
  (`SimpleGraph.isRigidityConnected_of_isVertexConnected_of_isRedundantlyRigidGraph`).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace SimpleGraph

open EuclideanGeometry

/-! ### 3. Glueing Generically 2-Rigid Subgraphs -/

section PlanarGlueing

/-- A vertex subset `S` of `G` is generically $2$-rigid if `|S| ≥ 2` and
`(G.induce S).rigidityRank 2 = 2|S| - 3`. -/
def IsRigidOn {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ (G.induce (S : Set V)).rigidityRank 2 = 2 * S.card - 3

@[simp] theorem not_isRigidOn_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ¬ G.IsRigidOn ∅ := by
  intro h; have := h.1; simp at this

/-- Two planar infinitesimal rigid motions agreeing at two distinct points are equal everywhere. -/
private lemma eq_of_isInfinitesimalRigidMotion_eq_pair
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv₁ : IsInfinitesimalRigidMotion v₁) (hv₂ : IsInfinitesimalRigidMotion v₂)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hx : v₁ x = v₂ x) (hy : v₁ y = v₂ y) : v₁ = v₂ := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := v₁ - v₂
  have hv : IsInfinitesimalRigidMotion v := fun a b ↦ by
    simp only [v, Pi.sub_apply]
    rw [show v₁ a - v₂ a - (v₁ b - v₂ b) = (v₁ a - v₁ b) - (v₂ a - v₂ b) by abel,
      inner_sub_left, hv₁ a b, hv₂ a b, sub_self]
  let A := (linearPartOfInfinitesimalRigidMotion hv).val
  have hA : IsSkewSymmetricLinearMap A := (linearPartOfInfinitesimalRigidMotion hv).property
  have hvx : v x = 0 := sub_eq_zero.mpr hx
  have hvy : v y = 0 := sub_eq_zero.mpr hy
  have hAw : A (x - y) = 0 := by
    rw [map_sub]
    change (v x - v 0) - (v y - v 0) = 0
    rw [hvx, hvy]; abel
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin 2), z = z 0 • e0 + z 1 • e1 := fun z ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  have h00 : ⟪A e0, e0⟫_ℝ = 0 := hA.inner_self_eq_zero e0
  have h11 : ⟪A e1, e1⟫_ℝ = 0 := hA.inner_self_eq_zero e1
  have h10 : ⟪A e1, e0⟫_ℝ = -⟪A e0, e1⟫_ℝ := by
    have h := hA e0 e1
    rw [real_inner_comm (A e1) e0] at h
    linarith
  have hinner0 : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, e0⟫_ℝ = u 0 := fun u ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e0]
  have hinner1 : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, e1⟫_ℝ = u 1 := fun u ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e1]
  let c : ℝ := ⟪A e0, e1⟫_ℝ
  have hAz0 : ∀ z : EuclideanSpace ℝ (Fin 2), (A z) 0 = -c * z 1 := fun z ↦ by
    conv_lhs => rw [← hinner0 (A z), hdecomp z]
    rw [map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h00, h10]
    dsimp only [c]; ring
  have hAz1 : ∀ z : EuclideanSpace ℝ (Fin 2), (A z) 1 = c * z 0 := fun z ↦ by
    conv_lhs => rw [← hinner1 (A z), hdecomp z]
    rw [map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h11]
    dsimp only [c]; ring
  have hw0 : (x - y) 0 ≠ 0 ∨ (x - y) 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hxy
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h.1
    · exact sub_eq_zero.mp h.2
  have hc0 : c = 0 := by
    rcases hw0 with h0 | h1
    · have h := congr_fun (congrArg WithLp.ofLp hAw) 1
      rw [hAz1] at h
      exact (mul_eq_zero.mp (by simpa using h)).resolve_right h0
    · have h := congr_fun (congrArg WithLp.ofLp hAw) 0
      rw [hAz0] at h
      have : -c = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_right h1
      linarith
  have hA0 : ∀ z : EuclideanSpace ℝ (Fin 2), A z = 0 := fun z ↦ by
    ext i; fin_cases i
    · change (A z) 0 = 0; rw [hAz0, hc0]; simp
    · change (A z) 1 = 0; rw [hAz1, hc0]; simp
  have hv0 : v 0 = 0 := by
    have hx0 : v x - v 0 = 0 := hA0 x
    rw [hvx, zero_sub, neg_eq_zero] at hx0
    exact hx0
  funext z
  have hz0 : v z - v 0 = 0 := hA0 z
  rw [hv0, sub_zero] at hz0
  exact sub_eq_zero.mp hz0

/-- Characterization of `IsRigidOn G S` via infinitesimal rigidity at a generic planar configuration
(valid for ALL `|S| ≥ 2`, including `|S| = 2`). -/
theorem isRigidOn_iff_isInfinitesimallyRigid_of_isGenericConfig {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS2 : 2 ≤ S.card)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : IsGenericConfig p) :
    G.IsRigidOn S ↔ IsInfinitesimallyRigid (G.induce (S : Set V))
      (p ∘ (Subtype.val : ↥(S : Set V) → V)) := by
  classical
  have hpS : IsGenericConfig (p ∘ (Subtype.val : ↥(S : Set V) → V)) :=
    hp.comp_injective Subtype.val_injective
  by_cases hS3 : 3 ≤ S.card
  · rw [IsRigidOn, and_iff_right hS2,
      isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig _
        (by simpa [Fintype.card_coe]) hpS]
    have hch : (2 + 1).choose 2 = 3 := by decide
    have hc : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    rw [hch, hc]
    omega
  · -- Case |S| = 2: both sides are equivalent to the unique pair in S being adjacent in G
    have h2 : S.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have hcard_coe : Fintype.card ↥(({a, b} : Finset V) : Set V) = 2 := by
      rw [← Finset.card_pair hab]; exact Fintype.card_coe {a, b}
    have hpa_ne : p a ≠ p b := fun h ↦ hab (hp.injective (by decide) h)
    have hrank_iff : (G.induce (({a, b} : Finset V) : Set V)).rigidityRank 2 = 1 ↔ G.Adj a b := by
      have hind := isRigidityIndep_of_card_le (G.induce (({a, b} : Finset V) : Set V))
        (d := 2) (by omega)
      rw [(isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mp hind,
        ← card_edgeFinsetOn_eq_natCard_induce]
      constructor
      · intro hcard1
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.edgeFinsetOn {a, b}).card)
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨huv, hu, hv⟩ := edgeFinsetOn_mk_mem.mp he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv.ne rfl).elim
          · exact huv
          · exact huv.symm
          · exact (huv.ne rfl).elim
      · intro hadj
        have heq : G.edgeFinsetOn {a, b} = {s(a, b)} := by
          ext e
          induction e using Sym2.inductionOn with
          | _ u v =>
            simp only [edgeFinsetOn_mk_mem, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨huv, rfl | rfl, rfl | rfl⟩
              · exact (huv.ne rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (huv.ne rfl).elim
            · intro hs
              rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hadj, Or.inl rfl, Or.inr rfl⟩
              · exact ⟨hadj.symm, Or.inr rfl, Or.inl rfl⟩
        rw [heq, Finset.card_singleton]
    have hrig_iff : IsInfinitesimallyRigid (G.induce (({a, b} : Finset V) : Set V))
        (p ∘ Subtype.val) ↔ G.Adj a b := by
      constructor
      · intro hrig
        by_contra hnadj
        let a' : ↥(({a, b} : Finset V) : Set V) := ⟨a, by simp⟩
        let b' : ↥(({a, b} : Finset V) : Set V) := ⟨b, by simp⟩
        let u : ↥(({a, b} : Finset V) : Set V) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ if x = a' then p a - p b else 0
        have hu_ker : u ∈ LinearMap.ker (asimowRothRigidityMap
            (G.induce (({a, b} : Finset V) : Set V)) (p ∘ Subtype.val)) := by
          rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
          intro x y hxy
          have hx := x.property; have hy := y.property
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
          · have hGxy : G.Adj x.val y.val := hxy
            rw [hx, hy] at hGxy; exact (hnadj hGxy).elim
          · have hGxy : G.Adj x.val y.val := hxy
            rw [hx, hy] at hGxy; exact (hnadj hGxy.symm).elim
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
        rw [isInfinitesimallyRigid_iff.mp hrig, mem_trivialFlexSubmodule_iff] at hu_ker
        obtain ⟨v, hv, hveq⟩ := hu_ker
        have hva : v (p a) = p a - p b := by
          have := congr_fun hveq a'; simpa [u, a'] using this
        have hvb : v (p b) = 0 := by
          have hne : b' ≠ a' := fun h ↦ hab (congrArg Subtype.val h).symm
          have := congr_fun hveq b'; simpa [u, hne] using this
        have h0 := hv (p a) (p b)
        rw [hva, hvb, sub_zero, real_inner_self_eq_norm_sq] at h0
        exact hpa_ne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
      · intro hadj
        rw [isInfinitesimallyRigid_iff]
        refine le_antisymm (fun u hu ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
        let a' : ↥(({a, b} : Finset V) : Set V) := ⟨a, by simp⟩
        let b' : ↥(({a, b} : Finset V) : Set V) := ⟨b, by simp⟩
        have horth : ⟪p a - p b, u a' - u b'⟫_ℝ = 0 :=
          (mem_infinitesimalFlexSubmodule_iff.mp hu) a' b' hadj
        let w : EuclideanSpace ℝ (Fin 2) := p a - p b
        let d : EuclideanSpace ℝ (Fin 2) := u a' - u b'
        have hw : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
          intro h0
          apply hpa_ne
          apply sub_eq_zero.mp
          ext i; fin_cases i
          · change w 0 = 0
            exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
          · change w 1 = 0
            exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
        have hwd : w 0 * d 0 + w 1 * d 1 = 0 := by
          have h := horth
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            star_trivial] at h
          change d 0 * w 0 + d 1 * w 1 = 0 at h
          linarith
        let c : ℝ := (w 0 * d 1 - w 1 * d 0) / (w 0 ^ 2 + w 1 ^ 2)
        let J : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          { toFun := fun z ↦ WithLp.toLp 2 ![-(c * z 1), c * z 0]
            map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
        have hJ_skew : IsSkewSymmetricLinearMap J := fun x y ↦ by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, J]; ring
        let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun z ↦ J z + (u a' - J (p a))
        refine mem_trivialFlexSubmodule_iff.mpr
          ⟨v, isInfinitesimalRigidMotion_of_skewSymmetric_add_const hJ_skew _, ?_⟩
        funext x
        have hx := x.property
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · have hxa : x = a' := Subtype.ext hx
          subst hxa; simp [v, a']
        · have hxb : x = b' := Subtype.ext hx
          subst hxb
          have hJw : J w = d := by
            ext i; fin_cases i
            · simp only [J, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
              have : -(c * w 1) * (w 0 ^ 2 + w 1 ^ 2) = d 0 * (w 0 ^ 2 + w 1 ^ 2) := by
                dsimp only [c]; field_simp [hw]; linear_combination -w 0 * hwd
              exact mul_right_cancel₀ hw this
            · simp only [J, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
              have : c * w 0 * (w 0 ^ 2 + w 1 ^ 2) = d 1 * (w 0 ^ 2 + w 1 ^ 2) := by
                dsimp only [c]; field_simp [hw]; linear_combination -w 1 * hwd
              exact mul_right_cancel₀ hw this
          have hsub : J (p b) + (u a' - J (p a)) = u a' - J w := by
            have : J w = J (p a) - J (p b) := map_sub J (p a) (p b)
            rw [this]; abel
          simp only [Function.comp_apply, b', v, hsub, hJw, d]; abel
    rw [IsRigidOn, and_iff_right hS2, Finset.card_pair hab, hrank_iff, hrig_iff]

/-- **Planar Glueing Theorem**: if `A, B ⊆ V` are generically $2$-rigid in `G` and share at least
two vertices, then `A ∪ B` is generically $2$-rigid in `G`. -/
theorem isRigidOn_union_of_card_inter_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsRigidOn A) (hB : G.IsRigidOn B) (hinter : 2 ≤ (A ∩ B).card) :
    G.IsRigidOn (A ∪ B) := by
  classical
  obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V 2
  have hAB2 : 2 ≤ (A ∪ B).card := hA.1.trans (Finset.card_le_card Finset.subset_union_left)
  rw [isRigidOn_iff_isInfinitesimallyRigid_of_isGenericConfig hAB2 hp, isInfinitesimallyRigid_iff]
  refine le_antisymm (fun u hu ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  have hA_rig := (isRigidOn_iff_isInfinitesimallyRigid_of_isGenericConfig hA.1 hp).mp hA
  have hB_rig := (isRigidOn_iff_isInfinitesimallyRigid_of_isGenericConfig hB.1 hp).mp hB
  let uA : ↥(A : Set V) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ u ⟨x.val, Finset.mem_coe.mpr (Finset.mem_union_left B x.property)⟩
  let uB : ↥(B : Set V) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ u ⟨x.val, Finset.mem_coe.mpr (Finset.mem_union_right A x.property)⟩
  have huA : uA ∈ LinearMap.ker
      (asimowRothRigidityMap (G.induce (A : Set V)) (p ∘ Subtype.val)) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro x y hxy
    exact (mem_infinitesimalFlexSubmodule_iff.mp hu)
      ⟨x.val, Finset.mem_coe.mpr (Finset.mem_union_left B x.property)⟩
      ⟨y.val, Finset.mem_coe.mpr (Finset.mem_union_left B y.property)⟩ hxy
  have huB : uB ∈ LinearMap.ker
      (asimowRothRigidityMap (G.induce (B : Set V)) (p ∘ Subtype.val)) := by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    intro x y hxy
    exact (mem_infinitesimalFlexSubmodule_iff.mp hu)
      ⟨x.val, Finset.mem_coe.mpr (Finset.mem_union_right A x.property)⟩
      ⟨y.val, Finset.mem_coe.mpr (Finset.mem_union_right A y.property)⟩ hxy
  obtain ⟨vA, hvA, hvA_eq⟩ := mem_trivialFlexSubmodule_iff.mp
    ((isInfinitesimallyRigid_iff.mp hA_rig) ▸ huA)
  obtain ⟨vB, hvB, hvB_eq⟩ := mem_trivialFlexSubmodule_iff.mp
    ((isInfinitesimallyRigid_iff.mp hB_rig) ▸ huB)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (A ∩ B).card)
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
  have hv_eq : vA = vB := eq_of_isInfinitesimalRigidMotion_eq_pair hvA hvB
    (fun h ↦ hxy (hp.injective (by decide) h))
    ((congr_fun hvA_eq ⟨x, hxA⟩).trans (congr_fun hvB_eq ⟨x, hxB⟩).symm)
    ((congr_fun hvA_eq ⟨y, hyA⟩).trans (congr_fun hvB_eq ⟨y, hyB⟩).symm)
  refine mem_trivialFlexSubmodule_iff.mpr ⟨vA, hvA, funext fun z ↦ ?_⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp z.property) with hzA | hzB
  · exact congr_fun hvA_eq ⟨z.val, hzA⟩
  · rw [hv_eq]; exact congr_fun hvB_eq ⟨z.val, hzB⟩

/-- Monotonicity of `IsRigidOn` under spanning supergraphs `G ≤ H`. -/
theorem IsRigidOn.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    {S : Finset V} (hG : G.IsRigidOn S) : H.IsRigidOn S := by
  refine ⟨hG.1, le_antisymm ?_ ?_⟩
  · have hcardS : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
    by_cases hS3 : 3 ≤ S.card
    · have hle := (H.induce (S : Set V)).rigidityRank_add_choose_le (d := 2)
        (by rw [hcardS]; exact hS3)
      have hch : (2 + 1).choose 2 = 3 := by decide
      rw [hch, hcardS] at hle; omega
    · have h2 : S.card = 2 := by have := hG.1; omega
      have hle := (H.induce (S : Set V)).rigidityRank_le_card_edgeSet 2
      have hcard : Nat.card (H.induce (S : Set V)).edgeSet ≤ 1 := by
        classical
        rw [Nat.card_eq_fintype_card, card_edgeSet]
        have h1 := (H.induce (S : Set V)).card_edgeFinset_le_card_choose_two
        rw [hcardS, h2] at h1; simpa using h1
      omega
  · have hle : G.induce (S : Set V) ≤ H.induce (S : Set V) := fun _ _ h ↦ hGH h
    rw [← hG.2]; exact rigidityRank_mono hle 2

end PlanarGlueing

/-! ### 4. Planar Rigidity Circuits ($\mathcal{R}_2$-Circuits) -/

section PlanarCircuits

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial characterization of a planar rigidity circuit `F` in `G.rigidityMatroid 2`:
letting `H = SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` and `S = edgeVertices F`,
1. `4 ≤ S.card`,
2. `F.card = 2 * S.card - 2`,
3. every proper subset `U ⊂ S` with `2 ≤ U.card` has at most `2 * U.card - 3` edges inside `U`,
4. `H.IsRigidOn S` (and hence `G.IsRigidOn S`),
5. `(H.induce S).IsRedundantlyRigidGraph 2`. -/
theorem isCircuit_planar_spec {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hC : (G.rigidityMatroid 2).IsCircuit (F : Set (Sym2 V))) :
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
    let S : Finset V := edgeVertices F
    4 ≤ S.card ∧
    F.card = 2 * S.card - 2 ∧
    (∀ U : Finset V, U ⊂ S → 2 ≤ U.card →
      (F.filter fun e ↦ ∀ v ∈ e, v ∈ U).card ≤ 2 * U.card - 3) ∧
    H.IsRigidOn S ∧
    (H.induce (S : Set V)).IsRedundantlyRigidGraph 2 := by
  classical
  dsimp only
  set H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  set S : Finset V := edgeVertices F
  have hCG : (F : Set (Sym2 V)) ⊆ G.edgeSet := hC.subset_ground
  have hH_le : H ≤ G := fromEdgeSet_le_of_subset hCG
  have hH_edgeSet : H.edgeSet = (F : Set (Sym2 V)) := edgeFinset_fromEdgeSet_eq_of_subset hCG
  have hH_on_eq : ∀ U : Finset V, H.edgeFinsetOn U = F.filter fun e ↦ ∀ v ∈ e, v ∈ U := fun U ↦ by
    ext e
    simp only [mem_edgeFinsetOn, mem_edgeFinset, hH_edgeSet, Finset.mem_coe, Finset.mem_filter]
  have hH_not_ind : ¬ H.IsRigidityIndep 2 := by
    intro hind
    rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hH_le 2,
      Matroid.restrict_indep_iff, hH_edgeSet] at hind
    exact hC.not_indep hind.1
  have hH_not_sp : ¬ H.IsLamanSparse := by
    rwa [← isRigidityIndep_two_iff_isLamanSparse]
  have hdel_ind : ∀ e ∈ F, (H.deleteEdges {e}).IsRigidityIndep 2 := by
    intro e he
    rw [isRigidityIndep_def,
      ← rigidityMatroid_restrict_of_le ((H.deleteEdges_le {e}).trans hH_le) 2,
      Matroid.restrict_indep_iff, edgeSet_deleteEdges, hH_edgeSet]
    exact ⟨hC.sdiff_singleton_indep (Finset.mem_coe.mpr he), Set.Subset.rfl⟩
  have hdel_sp : ∀ e ∈ F, (H.deleteEdges {e}).IsLamanSparse := fun e he ↦
    (isRigidityIndep_two_iff_isLamanSparse _).mp (hdel_ind e he)
  -- Pick a subset T violating (2, 3)-sparsity in H
  rw [isLamanSparse_iff_edgeFinsetOn] at hH_not_sp
  push Not at hH_not_sp
  obtain ⟨T, hT2, hT_gt⟩ := hH_not_sp
  -- Every edge e ∈ F must lie in H.edgeFinsetOn T
  have hF_sub_T : F ⊆ H.edgeFinsetOn T := by
    intro e heF
    by_contra hnot
    have hsp_del := ((isLamanSparse_iff_edgeFinsetOn _).mp (hdel_sp e heF)) T hT2
    have heq : (H.deleteEdges {e}).edgeFinsetOn T = H.edgeFinsetOn T := by
      ext e'
      simp only [mem_edgeFinsetOn, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun h ↦ hnot ?_⟩, h2⟩⟩
      subst h
      rw [hH_on_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hH_edgeSet ▸ h1), h2⟩
    rw [heq] at hsp_del
    omega
  have hFT_eq : H.edgeFinsetOn T = F := by
    refine Finset.Subset.antisymm ?_ hF_sub_T
    rw [hH_on_eq]; exact Finset.filter_subset _ _
  have hS_sub_T : S ⊆ T := by
    intro v hv
    obtain ⟨e, heF, hve⟩ := mem_edgeVertices.mp hv
    exact (mem_edgeFinsetOn.mp (hF_sub_T heF)).2 v hve
  obtain ⟨e₀, he₀C⟩ := hC.nonempty
  have he₀F : e₀ ∈ F := Finset.mem_coe.mp he₀C
  have hS2 : 2 ≤ S.card := by
    induction e₀ using Sym2.inductionOn with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp (hH_edgeSet ▸ he₀C)
      have hsub : ({u, v} : Finset V) ⊆ S := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · subst hwu; exact mem_edgeVertices.mpr ⟨s(w, v), he₀F, by simp⟩
        · subst hwv; exact mem_edgeVertices.mpr ⟨s(u, w), he₀F, by simp⟩
      simpa [Finset.card_pair huv.ne] using Finset.card_le_card hsub
  have hFS_eq : H.edgeFinsetOn S = F := by
    rw [hH_on_eq]
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun e heF ↦ ?_
    exact Finset.mem_filter.mpr ⟨heF, fun v hv ↦ mem_edgeVertices.mpr ⟨e, heF, hv⟩⟩
  have hdel_card : ∀ e ∈ F, ((H.deleteEdges {e}).edgeFinsetOn S).card + 1 = F.card := by
    intro e heF
    have heq : (H.deleteEdges {e}).edgeFinsetOn S = F.erase e := by
      ext e'
      simp only [mem_edgeFinsetOn, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff, Finset.mem_erase, hH_edgeSet, Finset.mem_coe]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1⟩, fun v hv ↦ mem_edgeVertices.mpr ⟨e', h2, hv⟩⟩⟩
    rw [heq, Finset.card_erase_add_one heF]
  have hF_le_S : F.card ≤ 2 * S.card - 2 := by
    have hsp0 := ((isLamanSparse_iff_edgeFinsetOn _).mp (hdel_sp e₀ he₀F)) S hS2
    have hc0 := hdel_card e₀ he₀F
    omega
  have hST : S = T := by
    have hle := Finset.card_le_card hS_sub_T
    rw [hFT_eq] at hT_gt
    exact Finset.eq_of_subset_of_card_le hS_sub_T (by omega)
  have hF_card : F.card = 2 * S.card - 2 := by
    rw [hFT_eq, ← hST] at hT_gt; omega
  have hcardS : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have hS4 : 4 ≤ S.card := by
    have hle : (H.induce (S : Set V)).edgeFinset.card ≤ (Fintype.card ↥(S : Set V)).choose 2 :=
      (H.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    have hcard_ind : (H.induce (S : Set V)).edgeFinset.card = F.card := by
      rw [← card_edgeSet, ← Nat.card_eq_fintype_card, ← card_edgeFinsetOn_eq_natCard_induce, hFS_eq]
    rw [hcard_ind, hF_card, hcardS] at hle
    by_contra hlt
    interval_cases hSc : S.card <;> norm_num at hle
  have hproper : ∀ U : Finset V, U ⊂ S → 2 ≤ U.card →
      (F.filter fun e ↦ ∀ v ∈ e, v ∈ U).card ≤ 2 * U.card - 3 := by
    intro U hUS hU2
    rw [← hH_on_eq U]
    have hne : H.edgeFinsetOn U ≠ F := by
      intro heq
      have hSU : S ⊆ U := by
        intro v hv
        obtain ⟨e, heF, hve⟩ := mem_edgeVertices.mp hv
        exact (mem_edgeFinsetOn.mp (heq.symm ▸ heF)).2 v hve
      exact hUS.not_subset hSU
    have hsub : H.edgeFinsetOn U ⊆ F := by rw [hH_on_eq]; exact Finset.filter_subset _ _
    obtain ⟨e, heF, heU⟩ := Finset.not_subset.mp (fun h ↦ hne (Finset.Subset.antisymm hsub h))
    have hsp := ((isLamanSparse_iff_edgeFinsetOn _).mp (hdel_sp e heF)) U hU2
    have heq : (H.deleteEdges {e}).edgeFinsetOn U = H.edgeFinsetOn U := by
      ext e'
      simp only [mem_edgeFinsetOn, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun h ↦ heU ?_⟩, h2⟩⟩
      subst h
      rw [hH_on_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hH_edgeSet ▸ h1), h2⟩
    rwa [heq] at hsp
  -- Deleting any edge e from H.induce S leaves a Laman graph on S, hence rank 2|S| - 3
  have hdel_rk : ∀ e ∈ F, ((H.deleteEdges {e}).induce (S : Set V)).rigidityRank 2 =
      2 * S.card - 3 := by
    intro e heF
    have hsub_ev : edgeVertices (H.deleteEdges {e}).edgeFinset ⊆ S := by
      refine edgeVertices_mono fun e' he' ↦ ?_
      rw [mem_edgeFinset, edgeSet_deleteEdges, hH_edgeSet] at he'
      exact Finset.mem_coe.mp he'.1
    rw [rigidityRank_induce_eq_of_edgeSet_subset hsub_ev 2,
      (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mp (hdel_ind e heF)]
    have hcard_e : Nat.card (H.deleteEdges {e}).edgeSet =
        ((H.deleteEdges {e}).edgeFinsetOn S).card := by
      rw [card_edgeFinsetOn_eq_natCard_induce]
      have hcard_eq : (H.deleteEdges {e}).edgeFinsetOn S = (H.deleteEdges {e}).edgeFinset := by
        ext e'
        simp only [mem_edgeFinsetOn, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff, hH_edgeSet, Finset.mem_coe]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v hv ↦ mem_edgeVertices.mpr ⟨e', h.1, hv⟩⟩⟩
      rw [← card_edgeFinsetOn_eq_natCard_induce, hcard_eq, ← card_edgeSet,
        ← Nat.card_eq_fintype_card]
    have hc := hdel_card e heF
    omega
  have hH_rk : (H.induce (S : Set V)).rigidityRank 2 = 2 * S.card - 3 := by
    have hge : 2 * S.card - 3 ≤ (H.induce (S : Set V)).rigidityRank 2 := by
      rw [← hdel_rk e₀ he₀F]
      have hle_ind : (H.deleteEdges {e₀}).induce (S : Set V) ≤ H.induce (S : Set V) :=
        fun _ _ h ↦ (H.deleteEdges_le {e₀}) h
      exact rigidityRank_mono hle_ind 2
    have hle := (H.induce (S : Set V)).rigidityRank_add_choose_le (d := 2)
      (by rw [hcardS]; omega)
    have hch : (2 + 1).choose 2 = 3 := by decide
    rw [hch, hcardS] at hle
    omega
  have hH_red : (H.induce (S : Set V)).IsRedundantlyRigidGraph 2 := by
    rw [isRedundantlyRigidGraph_two_iff, hcardS]
    refine ⟨by omega, by omega, fun e he ↦ ?_⟩
    let e' : Sym2 V := Sym2.map Subtype.val e
    have he'F : e' ∈ F := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeSet, induce_adj] at he
        exact Finset.mem_coe.mp (hH_edgeSet ▸ H.mem_edgeSet.mpr he)
    have heq_g : (H.induce (S : Set V)).deleteEdges {e} =
        (H.deleteEdges {e'}).induce (S : Set V) := by
      ext u v
      simp only [deleteEdges_adj, induce_adj, Set.mem_singleton_iff, e']
      refine and_congr_right fun _ ↦ not_congr ?_
      constructor
      · intro h; exact congrArg (Sym2.map Subtype.val) h
      · intro h; exact Sym2.map.injective Subtype.val_injective h
    rw [heq_g, hdel_rk e' he'F]
    omega
  exact ⟨hS4, hF_card, hproper, ⟨by omega, hH_rk⟩, hH_red⟩

end PlanarCircuits

/-- Every edge of `G` is independent in `G.rigidityMatroid 2` (so `G.rigidityMatroid 2` has no
loops). -/
theorem not_isLoop_rigidityMatroid_two {V : Type*} [Finite V] {G : SimpleGraph V} (e : Sym2 V) :
    ¬ (G.rigidityMatroid 2).IsLoop e := by
  classical
  cases nonempty_fintype V
  intro hloop
  have heG : e ∈ G.edgeSet := hloop.mem_ground
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e}
  have hH_le : H ≤ G := fromEdgeSet_le_of_subset (Set.singleton_subset_iff.mpr heG)
  have hH_edgeSet : H.edgeSet = {e} := by
    have h := edgeFinset_fromEdgeSet_eq_of_subset (G := G) (F := {e})
      (by simpa using heG)
    simpa [H] using h
  have hH_sp : H.IsLamanSparse := by
    rw [isLamanSparse_iff_edgeFinsetOn]
    intro S hS2
    have hsub : H.edgeFinsetOn S ⊆ ({e} : Finset (Sym2 V)) := by
      intro e' he'
      induction e' using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨huv, _, _⟩ := edgeFinsetOn_mk_mem.mp he'
        have h1 : s(u, v) ∈ H.edgeSet := H.mem_edgeSet.mpr huv
        rw [hH_edgeSet, Set.mem_singleton_iff] at h1
        exact Finset.mem_singleton.mpr h1
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  have hH_ind : H.IsRigidityIndep 2 := (isRigidityIndep_two_iff_isLamanSparse H).mpr hH_sp
  rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le hH_le 2, Matroid.restrict_indep_iff,
    hH_edgeSet] at hH_ind
  exact hloop.notMem_of_indep hH_ind.1 (Set.mem_singleton e)

/-! ### 5. $\mathcal{R}_2$-Connectedness Implies Generic $2$-Rigidity & Jackson–Jordán Thm. 3.2 -/

section RigidityConnectedRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every $\mathcal{R}_2$-connected graph `H` is generically $2$-rigid on the set of its
non-isolated vertices `edgeVertices H.edgeFinset`, which has cardinality at least `4`. -/
theorem isRigidOn_edgeVertices_of_isRigidityConnected {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.IsRigidityConnected 2) :
    4 ≤ (edgeVertices H.edgeFinset).card ∧ H.IsRigidOn (edgeVertices H.edgeFinset) := by
  classical
  have hMconn : (H.rigidityMatroid 2).Connected := hH.2
  have hE2 : 2 ≤ H.edgeFinset.card := by
    have := hH.1; rwa [Nat.card_eq_fintype_card, card_edgeSet] at this
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.edgeFinset.card)
  have hrel : (H.rigidityMatroid 2).CircuitRel e₁ e₂ :=
    (Matroid.connected_iff_forall_circuitRel.mp hMconn) e₁ (mem_edgeFinset.mp he₁)
      e₂ (mem_edgeFinset.mp he₂)
  obtain ⟨C₀, hC₀, _, _⟩ := (Matroid.circuitRel_iff_of_ne hne).mp hrel
  have hC₀_spec := isCircuit_planar_spec (F := C₀.toFinset) (by simpa using hC₀)
  let V_H : Finset V := edgeVertices H.edgeFinset
  have hS₀_sub : edgeVertices C₀.toFinset ⊆ V_H := by
    refine edgeVertices_mono fun e he ↦ ?_
    exact mem_edgeFinset.mpr (hC₀.subset_ground (Set.mem_toFinset.mp he))
  have hS₀_rig : H.IsRigidOn (edgeVertices C₀.toFinset) :=
    hC₀_spec.2.2.2.1.mono (fromEdgeSet_le_of_subset (by simpa using hC₀.subset_ground))
  have hV_H4 : 4 ≤ V_H.card := hC₀_spec.1.trans (Finset.card_le_card hS₀_sub)
  -- Pick a rigid subset M ⊆ V_H of maximum cardinality
  let Rset : Finset (Finset V) := V_H.powerset.filter fun S ↦ H.IsRigidOn S
  have hRne : Rset.Nonempty :=
    ⟨edgeVertices C₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀_sub, hS₀_rig⟩⟩
  obtain ⟨M, hMR, hMmax⟩ := Finset.exists_max_image Rset Finset.card hRne
  have hM_sub : M ⊆ V_H := Finset.mem_powerset.mp (Finset.mem_filter.mp hMR).1
  have hM_rig : H.IsRigidOn M := (Finset.mem_filter.mp hMR).2
  suffices hM_eq : M = V_H by exact ⟨hV_H4, by change H.IsRigidOn V_H; rwa [← hM_eq]⟩
  by_contra hne_MV
  -- X = edgeFinsetOn H M is a nonempty proper subset of H.edgeSet, hence not a separator
  let X : Set (Sym2 V) := (H.edgeFinsetOn M : Set (Sym2 V))
  have hX_sub : X ⊆ (H.rigidityMatroid 2).E := by
    intro e he
    exact mem_edgeFinset.mp (H.edgeFinsetOn_subset_edgeFinset M (Finset.mem_coe.mp he))
  have hX_ne_empty : X ≠ ∅ := by
    intro hemp
    have h0 : (H.edgeFinsetOn M).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.coe_eq_empty]; exact hemp
    have hle := (H.induce (M : Set V)).rigidityRank_le_card_edgeSet 2
    rw [← card_edgeFinsetOn_eq_natCard_induce, h0, hM_rig.2] at hle
    have := hM_rig.1
    omega
  have hX_ne_ground : X ≠ (H.rigidityMatroid 2).E := by
    intro heq
    obtain ⟨v, hvVH, hvM⟩ := Finset.not_subset.mp fun h ↦
      hne_MV (Finset.Subset.antisymm hM_sub h)
    obtain ⟨e, heH, hve⟩ := mem_edgeVertices.mp hvVH
    have heX : e ∈ X := heq.symm ▸ mem_edgeFinset.mp heH
    exact hvM ((mem_edgeFinsetOn.mp (Finset.mem_coe.mp heX)).2 v hve)
  have hnot_sep : ¬ (H.rigidityMatroid 2).IsSeparator X := fun hsep ↦
    (hMconn.eq_empty_or_eq_ground_of_isSeparator hsep).elim hX_ne_empty hX_ne_ground
  rw [Matroid.isSeparator_iff_forall_isCircuit] at hnot_sep
  push Not at hnot_sep
  obtain ⟨C, hC, hnot_sub, hnot_disj⟩ := hnot_sep hX_sub
  have hC_spec := isCircuit_planar_spec (F := C.toFinset) (by simpa using hC)
  let SC : Finset V := edgeVertices C.toFinset
  have hSC_sub : SC ⊆ V_H := edgeVertices_mono fun e he ↦
    mem_edgeFinset.mpr (hC.subset_ground (Set.mem_toFinset.mp he))
  have hSC_rig : H.IsRigidOn SC :=
    hC_spec.2.2.2.1.mono (fromEdgeSet_le_of_subset (by simpa using hC.subset_ground))
  -- Since C meets X, |M ∩ SC| ≥ 2
  obtain ⟨e_in, heC_in, heX_in⟩ := Set.not_disjoint_iff.mp hnot_disj
  have hinter2 : 2 ≤ (M ∩ SC).card := by
    induction e_in using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, huM, hvM⟩ := edgeFinsetOn_mk_mem.mp (Finset.mem_coe.mp heX_in)
      have huSC : u ∈ SC := mem_edgeVertices.mpr ⟨s(u, v), Set.mem_toFinset.mpr heC_in, by simp⟩
      have hvSC : v ∈ SC := mem_edgeVertices.mpr ⟨s(u, v), Set.mem_toFinset.mpr heC_in, by simp⟩
      have hsub : ({u, v} : Finset V) ⊆ M ∩ SC := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨huM, huSC⟩
        · exact Finset.mem_inter.mpr ⟨hvM, hvSC⟩
      simpa [Finset.card_pair huv.ne] using Finset.card_le_card hsub
  -- Since C ⊄ X, some vertex of SC lies outside M
  obtain ⟨e_out, heC_out, heX_out⟩ := Set.not_subset.mp hnot_sub
  have hex_new : ∃ w ∈ SC, w ∉ M := by
    induction e_out using Sym2.inductionOn with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp (hC.subset_ground heC_out)
      have hnot : ¬ (u ∈ M ∧ v ∈ M) := fun ⟨hu, hv⟩ ↦
        heX_out (Finset.mem_coe.mpr (edgeFinsetOn_mk_mem.mpr ⟨huv, hu, hv⟩))
      by_cases hu : u ∈ M
      · exact ⟨v, mem_edgeVertices.mpr ⟨s(u, v), Set.mem_toFinset.mpr heC_out, by simp⟩,
          fun hv ↦ hnot ⟨hu, hv⟩⟩
      · exact ⟨u, mem_edgeVertices.mpr ⟨s(u, v), Set.mem_toFinset.mpr heC_out, by simp⟩, hu⟩
  obtain ⟨w, hwSC, hwM⟩ := hex_new
  have hMSC_rig : H.IsRigidOn (M ∪ SC) :=
    isRigidOn_union_of_card_inter_ge_two hM_rig hSC_rig hinter2
  have hMSC_mem : M ∪ SC ∈ Rset :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hM_sub hSC_sub), hMSC_rig⟩
  have hlt : M.card < (M ∪ SC).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
      fun heq ↦ hwM (heq ▸ Finset.mem_union_right M hwSC)⟩)
  have hle := hMmax (M ∪ SC) hMSC_mem
  omega

/-- Auxiliary: additivity of matroid rank across a finite family of pairwise disjoint separators. -/
private lemma rk_biUnion_eq_sum_of_isSeparator {α ι : Type*} {M : Matroid α} [M.RankFinite]
    (s : Finset ι) (f : ι → Set α)
    (hsep : ∀ i ∈ s, M.IsSeparator (f i))
    (hdisj : Set.Pairwise (s : Set ι) fun i j ↦ Disjoint (f i) (f j)) :
    M.rk (⋃ i ∈ s, f i) = ∑ i ∈ s, M.rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsep_a : M.IsSeparator (f a) := hsep a (Finset.mem_insert_self a s)
    have hsep_s : M.IsSeparator (⋃ i ∈ s, f i) := by
      have h' : (⋃ i ∈ s, f i) = ⋃₀ ((fun i ↦ f i) '' (s : Set ι)) := by ext x; simp
      rw [h']
      refine Matroid.IsSeparator.sUnion ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hsep i (Finset.mem_insert_of_mem hi)
    have hdisj_as : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hunion, Finset.sum_insert ha]
    have hsub_u : f a ∪ ⋃ i ∈ s, f i ⊆ M.E :=
      Set.union_subset hsep_a.subset_ground hsep_s.subset_ground
    -- Apply separator rank additivity on M ↾ (f a ∪ ⋃ i ∈ s, f i)
    let U := f a ∪ ⋃ i ∈ s, f i
    have hsep_res : (M.restrict U).IsSeparator (f a) := by
      have h := hsep_a.restrict (R := U) hsub_u
      rwa [Set.inter_eq_left.mpr Set.subset_union_left] at h
    have hrk_add := (Matroid.isSeparator_iff_rk_add_rk_compl_eq_rank.mp hsep_res).2
    rw [← Matroid.rk_ground (M.restrict U), Matroid.restrict_ground_eq,
      Matroid.restrict_rk_eq _ Set.Subset.rfl,
      Matroid.restrict_rk_eq _ Set.subset_union_left,
      Matroid.restrict_rk_eq _ Set.sdiff_subset] at hrk_add
    have hsdiff : U \ f a = ⋃ i ∈ s, f i := by
      ext x
      simp only [U, Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨h1 | h2, hna⟩
        · exact (hna h1).elim
        · exact h2
      · intro h2
        exact ⟨Or.inr h2, fun ha' ↦ hdisj_as.notMem_of_mem_left ha' h2⟩
    rw [hsdiff] at hrk_add
    rw [← hrk_add, ih (fun i hi ↦ hsep i (Finset.mem_insert_of_mem hi))
      (hdisj.mono (Finset.subset_insert a s))]

omit [DecidableEq V] in
/-- **Jackson–Jordán Theorem 3.2**: every $3$-vertex-connected, redundantly $2$-rigid finite graph
is $\mathcal{R}_2$-connected. -/
theorem isRigidityConnected_of_isVertexConnected_of_isRedundantlyRigidGraph
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (hred : G.IsRedundantlyRigidGraph 2) :
    G.IsRigidityConnected 2 := by
  classical
  have hV4 : 4 ≤ Fintype.card V := by
    have hcard := (SimpleGraph.isVertexConnected_iff.mp h3).1
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  have hrk_G : G.rigidityRank 2 = 2 * Fintype.card V - 3 := by
    have h := (isRedundantlyRigidGraph_two_iff.mp hred).2.1; omega
  have hno_br : ∀ e ∈ G.edgeSet, ¬ G.IsRigidityBridge 2 e :=
    (isRedundantlyRigidGraph_iff_not_isRigidityBridge.mp hred).2.2
  have hE_ge2 : 2 ≤ Nat.card G.edgeSet := by
    have hle := G.rigidityRank_le_card_edgeSet 2; omega
  refine ⟨hE_ge2, ?_⟩
  let M := G.rigidityMatroid 2
  by_contra hnot_conn
  let Q := Quotient M.circuitRelSetoid
  -- Each q : Q defines a circuit-equivalence class E_q, subgraph H_q, and vertex set V_q
  let E_q : Q → Set (Sym2 V) := fun q ↦
    {e : Sym2 V | ∃ he : e ∈ M.E, Quotient.mk M.circuitRelSetoid ⟨e, he⟩ = q}
  let H_q : Q → SimpleGraph V := fun q ↦ SimpleGraph.fromEdgeSet (E_q q)
  let V_q : Q → Finset V := fun q ↦ edgeVertices (E_q q).toFinset
  have hE_sub : ∀ q : Q, E_q q ⊆ G.edgeSet := fun q e ⟨he, _⟩ ↦ he
  have hH_le : ∀ q : Q, H_q q ≤ G := fun q ↦ fromEdgeSet_le_of_subset (hE_sub q)
  have hH_edgeSet : ∀ q : Q, (H_q q).edgeSet = E_q q := fun q ↦ by
    have hF : ((E_q q).toFinset : Set (Sym2 V)) = E_q q := Set.coe_toFinset _
    change (SimpleGraph.fromEdgeSet (E_q q)).edgeSet = E_q q
    rw [← hF]
    exact edgeFinset_fromEdgeSet_eq_of_subset (G := G) (F := (E_q q).toFinset) (hF.symm ▸ hE_sub q)
  have hE_sep : ∀ q : Q, M.IsSeparator (E_q q) := fun q ↦ by
    obtain ⟨⟨e₀, he₀⟩, rfl⟩ := Quotient.exists_rep q
    have heq : E_q (Quotient.mk M.circuitRelSetoid ⟨e₀, he₀⟩) =
        {f ∈ M.E | M.CircuitRel e₀ f} := by
      ext f
      simp only [E_q, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hf, hq⟩
        exact ⟨hf, (Quotient.eq.mp hq).symm⟩
      · rintro ⟨hf, hrel⟩
        exact ⟨hf, Quotient.sound hrel.symm⟩
    rw [heq]
    exact M.isSeparator_setOf_circuitRel e₀
  have hE_disj : Set.Pairwise ((Finset.univ : Finset Q) : Set Q)
      fun q₁ q₂ ↦ Disjoint (E_q q₁) (E_q q₂) := by
    intro q₁ _ q₂ _ hne
    rw [Set.disjoint_left]
    rintro e ⟨he₁, hq₁⟩ ⟨he₂, hq₂⟩
    exact hne (hq₁.symm.trans hq₂)
  have hE_union : (⋃ q ∈ (Finset.univ : Finset Q), E_q q) = M.E := by
    ext e
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, E_q, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨Quotient.mk M.circuitRelSetoid ⟨e, he⟩, he, rfl⟩⟩
  -- Every equivalence class has at least 2 edges and is R_2-connected
  have hH_conn : ∀ q : Q, (H_q q).IsRigidityConnected 2 := fun q ↦ by
    obtain ⟨⟨e₀, he₀⟩, rfl⟩ := Quotient.exists_rep q
    let q₀ := Quotient.mk M.circuitRelSetoid ⟨e₀, he₀⟩
    have he₀_mem : e₀ ∈ E_q q₀ := ⟨he₀, rfl⟩
    have hge2 : 2 ≤ Nat.card (H_q q₀).edgeSet := by
      rw [hH_edgeSet]
      by_contra hlt
      have hcard1 : (E_q q₀).toFinset.card = 1 := by
        have hpos : 0 < (E_q q₀).toFinset.card :=
          Finset.card_pos.mpr ⟨e₀, Set.mem_toFinset.mpr he₀_mem⟩
        have hle : (E_q q₀).toFinset.card = Nat.card (E_q q₀) := by
          rw [Nat.card_eq_fintype_card]; simp
        omega
      have hsing : E_q q₀ = {e₀} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have he₀x : e₀ = x := Finset.mem_singleton.mp (hx ▸ Set.mem_toFinset.mpr he₀_mem)
        subst he₀x
        rw [← Set.coe_toFinset (E_q q₀), hx, Finset.coe_singleton]
      have hsep_sing : M.IsSeparator {e₀} := hsing ▸ hE_sep q₀
      rcases Matroid.singleton_isSeparator_iff.mp hsep_sing with hloop | hcoloop
      · exact not_isLoop_rigidityMatroid_two e₀ hloop
      · exact hno_br e₀ he₀ hcoloop
    refine ⟨hge2, ?_⟩
    rw [← rigidityMatroid_restrict_of_le (hH_le q₀) 2, hH_edgeSet]
    refine Matroid.connected_of_forall_circuitRel fun e he f hf ↦ ?_
    rw [Matroid.restrict_ground_eq] at he hf
    by_cases hef : e = f
    · exact hef ▸ Matroid.circuitRel_refl (by rwa [Matroid.restrict_ground_eq])
    · obtain ⟨heE, hqe⟩ := he
      obtain ⟨hfE, hqf⟩ := hf
      have hrelM : M.CircuitRel e f := Quotient.eq.mp (hqe.trans hqf.symm)
      obtain ⟨C, hC, heC, hfC⟩ := (Matroid.circuitRel_iff_of_ne hef).mp hrelM
      have hC_sub : C ⊆ E_q q₀ :=
        ((hE_sep q₀).subset_or_disjoint_of_isCircuit hC).resolve_right
          (Set.not_disjoint_iff.mpr ⟨e, heC, heE, hqe⟩)
      have hC_res : (M.restrict (E_q q₀)).IsCircuit C :=
        (Matroid.restrict_isCircuit_iff (hR := hE_sub q₀)).mpr ⟨hC, hC_sub⟩
      exact hC_res.circuitRel heC hfC
  have hV_spec : ∀ q : Q, 4 ≤ (V_q q).card ∧ M.rk (E_q q) = 2 * (V_q q).card - 3 := fun q ↦ by
    have hspec := isRigidOn_edgeVertices_of_isRigidityConnected (hH_conn q)
    have hVeq : ∀ (inst : Fintype (H_q q).edgeSet),
        edgeVertices (@edgeFinset V (H_q q) inst) = V_q q := fun inst ↦ by
      congr 1; ext e; simp [@mem_edgeFinset V (H_q q) e inst, hH_edgeSet q]
    rw [hVeq] at hspec
    refine ⟨hspec.1, ?_⟩
    have hrk_eq : M.rk (E_q q) = (H_q q).rigidityRank 2 := by
      rw [SimpleGraph.rigidityRank_def, ← rigidityMatroid_restrict_of_le (hH_le q) 2,
        hH_edgeSet q, ← Matroid.rk_ground, Matroid.restrict_ground_eq,
        Matroid.restrict_rk_eq _ Set.Subset.rfl]
    rw [hrk_eq, ← rigidityRank_induce_eq_of_edgeSet_subset (G := H_q q) (S := V_q q)
      (by rw [hVeq]), hspec.2.2]
  -- Rank additivity across all Q components
  have hrk_sum : 2 * Fintype.card V - 3 = ∑ q : Q, (2 * (V_q q).card - 3) := by
    have hadd := rk_biUnion_eq_sum_of_isSeparator (Finset.univ : Finset Q) E_q
      (fun q _ ↦ hE_sep q) hE_disj
    rw [hE_union, Matroid.rk_ground] at hadd
    have hM_rk : M.rank = 2 * Fintype.card V - 3 := by
      rw [← SimpleGraph.rigidityRank_def]; exact hrk_G
    rw [hM_rk] at hadd
    rw [hadd]
    exact Finset.sum_congr rfl fun q _ ↦ (hV_spec q).2
  -- Since M is not connected, there are at least 2 components
  have hm2 : 2 ≤ Fintype.card Q := by
    by_contra hlt
    apply hnot_conn
    refine Matroid.connected_of_forall_circuitRel fun e he f hf ↦ ?_
    have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Quotient.eq.mp (Subsingleton.elim
      (Quotient.mk M.circuitRelSetoid ⟨e, he⟩) (Quotient.mk M.circuitRelSetoid ⟨f, hf⟩))
  -- Every vertex v ∈ V belongs to at least one V_q (since G is 3-connected, hence connected on ≥ 4)
  have hv_cov : ∀ v : V, ∃ q : Q, v ∈ V_q q := fun v ↦ by
    have hconn : G.Preconnected := by
      have h0 := (SimpleGraph.isVertexConnected_iff.mp h3).2 (by simp : (∅ : Set V).encard < 3)
      intro x y
      obtain ⟨w⟩ := h0 ⟨x, Set.notMem_empty x⟩ ⟨y, Set.notMem_empty y⟩
      exact ⟨w.map (Embedding.induce _).toHom⟩
    obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    obtain ⟨w⟩ := hconn v u
    cases w with
    | nil => exact (huv rfl).elim
    | @cons _ b _ hvb _ =>
      let e : Sym2 V := s(v, b)
      have heG : e ∈ M.E := G.mem_edgeSet.mpr hvb
      refine ⟨Quotient.mk M.circuitRelSetoid ⟨e, heG⟩, ?_⟩
      exact mem_edgeVertices.mpr ⟨e, Set.mem_toFinset.mpr ⟨heG, rfl⟩, by simp [e]⟩
  -- Define shared vertex sets Y_q and component degree degQ v
  let degQ : V → ℕ := fun v ↦ (Finset.univ.filter fun q : Q ↦ v ∈ V_q q).card
  let Y_q : Q → Finset V := fun q ↦ (V_q q).filter fun v ↦ 2 ≤ degQ v
  have hdeg_pos : ∀ v : V, 1 ≤ degQ v := fun v ↦ by
    obtain ⟨q, hq⟩ := hv_cov v
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  have hdouble_V : ∑ q : Q, (V_q q).card = ∑ v : V, degQ v := by
    have h1 : ∀ q : Q, (V_q q).card = ∑ v : V, if v ∈ V_q q then 1 else 0 := fun q ↦ by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext v; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones _).symm
  have hdouble_Y : ∑ q : Q, (Y_q q).card =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ degQ v), degQ v := by
    have h1 : ∀ q : Q, (Y_q q).card =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ degQ v), if v ∈ V_q q then 1 else 0 := fun q ↦ by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1; ext v; simp [Y_q, and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones _).symm
  -- Counting bound: ∑ q, (Y_q q).card ≤ 3 * |Q| - 3 < 3 * |Q|
  have hsum_deg_sub : 2 * (∑ v : V, (degQ v - 1)) = 3 * Fintype.card Q - 3 := by
    have h1 : ∑ q : Q, (2 * (V_q q).card - 3) + 3 * Fintype.card Q =
        2 * ∑ q : Q, (V_q q).card := by
      rw [Finset.mul_sum, show 3 * Fintype.card Q = ∑ _ : Q, 3 by simp [mul_comm],
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have := (hV_spec q).1; omega
    have h2 : ∑ v : V, (degQ v - 1) + Fintype.card V = ∑ v : V, degQ v := by
      rw [show Fintype.card V = ∑ _ : V, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have := hdeg_pos v; omega
    omega
  have hsum_Y_lt : ∑ q : Q, (Y_q q).card < 3 * Fintype.card Q := by
    have hle1 : ∑ q : Q, (Y_q q).card ≤
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ degQ v), 2 * (degQ v - 1) := by
      rw [hdouble_Y]
      exact Finset.sum_le_sum fun v hv ↦ by
        have hv2 := (Finset.mem_filter.mp hv).2; omega
    have hle2 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ degQ v), 2 * (degQ v - 1) ≤
        2 * ∑ v : V, (degQ v - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hle := hle1.trans hle2
    rw [hsum_deg_sub] at hle
    omega
  -- Pigeonhole: some q₀ has (Y_q q₀).card ≤ 2
  have hex_q₀ : ∃ q₀ : Q, (Y_q q₀).card ≤ 2 := by
    by_contra! hall
    have hge : 3 * Fintype.card Q ≤ ∑ q : Q, (Y_q q).card := by
      rw [show 3 * Fintype.card Q = ∑ _ : Q, 3 by simp [mul_comm]]
      exact Finset.sum_le_sum fun q _ ↦ hall q
    omega
  obtain ⟨q₀, hY_le2⟩ := hex_q₀
  -- Pick u ∈ V_q q₀ \ Y_q q₀ and w ∈ V_q q₁ \ V_q q₀ (for some q₁ ≠ q₀)
  have hu_ex : ∃ u ∈ V_q q₀, u ∉ Y_q q₀ := by
    have hcard : (Y_q q₀).card < (V_q q₀).card := by have := (hV_spec q₀).1; omega
    exact Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨u, hu_in, hu_notY⟩ := hu_ex
  obtain ⟨q₁, hq₁_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) q₀
  have hV₁_inter_sub : V_q q₁ ∩ V_q q₀ ⊆ Y_q q₀ := by
    intro v hv
    obtain ⟨hv1, hv0⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_filter.mpr ⟨hv0, ?_⟩
    have hsub : ({q₁, q₀} : Finset Q) ⊆ Finset.univ.filter (fun q : Q ↦ v ∈ V_q q) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [degQ, Finset.card_pair hq₁_ne] using Finset.card_le_card hsub
  have hw_ex : ∃ w ∈ V_q q₁, w ∉ V_q q₀ := by
    by_contra! hsub
    have hinter_eq : V_q q₁ ∩ V_q q₀ = V_q q₁ := Finset.inter_eq_left.mpr hsub
    have hle := Finset.card_le_card (hinter_eq ▸ hV₁_inter_sub)
    have h4 := (hV_spec q₁).1
    omega
  obtain ⟨w, _, hw_not0⟩ := hw_ex
  have hw_notY : w ∉ Y_q q₀ := fun hwY ↦ hw_not0 (Finset.mem_filter.mp hwY).1
  -- Since G is 3-vertex-connected and |Y_q q₀| ≤ 2, G - Y_q q₀ is preconnected
  have henc : ((Y_q q₀ : Finset V) : Set V).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : (Y_q q₀).card < 3)
  have hpre := (SimpleGraph.isVertexConnected_iff.mp h3).2 henc
  obtain ⟨walk⟩ := hpre ⟨u, Finset.mem_coe.not.mpr hu_notY⟩ ⟨w, Finset.mem_coe.not.mpr hw_notY⟩
  -- Along the walk from u ∈ V_q q₀ to w ∉ V_q q₀, find an edge crossing out of V_q q₀
  have hcross : ∀ {a b : ((Y_q q₀ : Set V)ᶜ : Set V)}
      (p : (G.induce (Y_q q₀ : Set V)ᶜ).Walk a b),
      a.val ∈ V_q q₀ → b.val ∉ V_q q₀ →
      ∃ x y : V, x ∈ V_q q₀ ∧ x ∉ Y_q q₀ ∧ y ∉ V_q q₀ ∧ G.Adj x y := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a c b hac p' ih =>
      intro ha hb
      by_cases hc : c.val ∈ V_q q₀
      · exact ih hc hb
      · exact ⟨a.val, c.val, ha, a.property, hc, hac⟩
  obtain ⟨x, y, hx0, hx_notY, hy_not0, hxy⟩ := hcross walk hu_in hw_not0
  let e_xy : Sym2 V := s(x, y)
  have he_xy : e_xy ∈ M.E := G.mem_edgeSet.mpr hxy
  let q' : Q := Quotient.mk M.circuitRelSetoid ⟨e_xy, he_xy⟩
  have hx_q' : x ∈ V_q q' :=
    mem_edgeVertices.mpr ⟨e_xy, Set.mem_toFinset.mpr ⟨he_xy, rfl⟩, by simp [e_xy]⟩
  have hy_q' : y ∈ V_q q' :=
    mem_edgeVertices.mpr ⟨e_xy, Set.mem_toFinset.mpr ⟨he_xy, rfl⟩, by simp [e_xy]⟩
  by_cases hqq : q' = q₀
  · exact hy_not0 (hqq ▸ hy_q')
  · apply hx_notY
    refine Finset.mem_filter.mpr ⟨hx0, ?_⟩
    have hsub : ({q', q₀} : Finset Q) ⊆ Finset.univ.filter (fun q : Q ↦ x ∈ V_q q) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    simpa [degQ, Finset.card_pair hqq] using Finset.card_le_card hsub

end RigidityConnectedRigidity

end SimpleGraph
