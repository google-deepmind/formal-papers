module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Defs

/-!
# Brauer Configuration Summation Identities, Ribbon-Graph Permutations, and Examples

This module establishes the fundamental finite double-counting, valency, and polygon-cardinality
identities for `BrauerConfiguration`, constructs the hypermap and Tutte ribbon-graph bridge
`BrauerConfiguration.ofPolygonPerm` directly from fixed-point-free permutations in `Equiv.Perm`,
and provides concrete nontrivial Brauer graphs and Brauer configurations witnessing both
satisfiability and non-tautology of all predicates and mixin classes.

## Main declarations

- `BrauerConfiguration.valency_eq_card_vertexFinset`, `BrauerConfiguration.sum_occ_eq_valency`,
  `BrauerConfiguration.occ_le_valency`, `BrauerConfiguration.sum_valency_eq_card`,
  `BrauerConfiguration.sum_vertex_occ_eq_polygonSize`,
  `BrauerConfiguration.polygonSize_le_sum_m_mul_occ_sq`,
  `BrauerConfiguration.sum_polygonSize_eq_card`,
  `BrauerConfiguration.card_eq_two_mul_card_polygon`:
  orbit cardinality, double-counting summation identities, quadratic occurrence bound, and edge
  half-edge count formula $|H| = 2 |\Gamma_1|$ for Brauer graphs.
- `BrauerConfiguration.ofPolygonPerm`, `BrauerConfiguration.isEdge_ofPolygonPerm_of_involutive`,
  `BrauerConfiguration.partner_ofPolygonPerm_of_involutive`,
  `BrauerConfiguration.isBrauerGraph_ofPolygonPerm_of_involutive`: canonical hypermap and
  ribbon-graph constructor from `Equiv.Perm` recovering $\overline{h} = \tau(h)$ when $\tau$ is a
  fixed-point-free involution.
- `BrauerConfiguration.loopBrauerGraph`, `BrauerConfiguration.intervalBrauerGraph`,
  `BrauerConfiguration.triangleBrauerConfig`,
  `BrauerConfiguration.disconnectedTwoLoopsBrauerConfig`,
  `BrauerConfiguration.allTruncatedEdgeBrauerConfig`, `BrauerConfiguration.doubleEdgeBrauerGraph`:
  concrete Brauer graphs and Brauer configurations on `Fin 2`, `Fin 3`, and `Fin 4`.
-/

@[expose] public section

section OccurrenceAndValencySums

namespace BrauerConfiguration

/-- The number of proper orbit steps $0 < m < \ell(h)$ at angle $h$ equals $\ell(h) - 1$. -/
theorem card_properOrbitStep {H : Type*} (Γ : BrauerConfiguration H) (h : H) :
    Fintype.card {m : Fin (Γ.specialCycleLength h) // 0 < (m : ℕ)} =
      Γ.specialCycleLength h - 1 := by
  generalize Γ.specialCycleLength h = n
  cases n with
  | zero => rw [Nat.zero_sub, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨m, _⟩ ↦ Fin.elim0 m⟩
  | succ d =>
    let e : {m : Fin (d + 1) // 0 < (m : ℕ)} ≃ Fin d :=
      ⟨fun x ↦ ⟨(x.val : ℕ) - 1, by have := x.val.isLt; have := x.property; omega⟩,
        fun j ↦ ⟨⟨(j : ℕ) + 1, by omega⟩, Nat.succ_pos _⟩,
        fun ⟨⟨_, _⟩, hm₁⟩ ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel hm₁)), fun ⟨_, _⟩ ↦ rfl⟩
    rw [Nat.succ_sub_one, Fintype.card_congr e, Fintype.card_fin]

variable {H : Type*} [Fintype H]

/-- Exact equality $\mathrm{val}(w) = |s^{-1}(w)|$: on a finite angle type $H$, the minimal period
of any angle at $w$ equals the cardinality of `BrauerConfiguration.vertexFinset` $w$. -/
theorem valency_eq_card_vertexFinset (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.valency w = (Γ.vertexFinset w).card := by
  classical
  obtain ⟨h, rfl⟩ := Γ.s_surjective w
  rw [valency_s, anglePeriod_def]
  let n := Function.minimalPeriod Γ.σ h
  have hn_pos : 0 < n :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Γ.σ.injective.mem_periodicPts h)
  let φ : Fin n → H := fun i ↦ (Γ.σ ^ (i : ℕ)) h
  have hφ_inj : Function.Injective φ := fun i j hij ↦ Fin.ext <| by
    simp only [φ, Equiv.Perm.coe_pow] at hij
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hij
  have himg : Finset.univ.image φ = Γ.vertexFinset (Γ.s h) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_vertexFinset_iff, s_eq_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact Equiv.Perm.SameCycle.rfl.pow_left
    · intro hsc
      rcases hsc.symm with ⟨z, rfl⟩
      have hper_z : (Γ.σ ^ (n : ℤ)) h = h := by
        rw [zpow_natCast, Equiv.Perm.coe_pow]
        exact Function.isPeriodicPt_minimalPeriod Γ.σ h
      let r : ℤ := z % (n : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (by omega)
      have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
      refine ⟨⟨r.toNat, by omega⟩, ?_⟩
      change (Γ.σ ^ (r.toNat : ℤ)) h = (Γ.σ ^ z) h
      rw [Int.toNat_of_nonneg hr_nonneg]
      conv_rhs => rw [← Int.emod_add_mul_ediv z (n : ℤ), zpow_add, Equiv.Perm.mul_apply,
        zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper_z]
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]

/-- Exact summation identity $\mathrm{val}(w) = \sum_{U \in \Gamma_1} \mathrm{occ}(w, U)$ on a
finite angle type $H$. -/
theorem sum_occ_eq_valency (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] (w : Γ.Vertex) :
    ∑ U : Γ.Polygon, Γ.occ w U = Γ.valency w := by
  classical
  rw [Γ.valency_eq_card_vertexFinset w, Γ.vertexFinset_def w]
  simp_rw [Γ.occ_eq_card_filter w]
  rw [← Finset.card_biUnion]
  · congr 1
    ext h
    simp
  · intro U₁ _ U₂ _ hne
    exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
      exact hne (hh₁.2.symm.trans hh₂.2)

/-- For every vertex $v \in \Gamma_0$ and polygon $U \in \Gamma_1$ of a Brauer configuration
$\Gamma$ on a finite angle type $H$, the occurrence count $\mathrm{occ}(v, U)$ is at most the
vertex valency $\mathrm{val}(v)$. -/
theorem occ_le_valency (Γ : BrauerConfiguration H) (v : Γ.Vertex) (U : Γ.Polygon) :
    Γ.occ v U ≤ Γ.valency v := by
  classical
  rw [← Γ.sum_occ_eq_valency v]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ U)

/-- Exact vertex-orbit partition identity $\sum_{w \in \Gamma_0} \mathrm{val}(w) = |H|$ on a finite
angle type $H$. -/
theorem sum_valency_eq_card [DecidableEq H] (Γ : BrauerConfiguration H) :
    ∑ w : Γ.Vertex, Γ.valency w = Fintype.card H := by
  simp_rw [Γ.valency_eq_card_vertexFinset]
  rw [← Finset.card_biUnion, ← Finset.card_univ]
  · congr 1
    ext h
    simp
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦
      hne (((Γ.mem_vertexFinset_iff).mp hh₁).symm.trans ((Γ.mem_vertexFinset_iff).mp hh₂))

/-- Exact summation identity $\# U = \sum_{w \in \Gamma_0} \mathrm{occ}(w, U)$ on a finite angle
type $H$. -/
theorem sum_vertex_occ_eq_polygonSize [DecidableEq H] (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    ∑ w : Γ.Vertex, Γ.occ w U = Γ.polygonSize U := by
  classical
  rw [Γ.polygonSize_def U, Γ.polygonFinset_def U]
  simp_rw [fun w ↦ Γ.occ_eq_card_filter w U]
  rw [← Finset.card_biUnion]
  · congr 1
    ext h
    simp
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
      exact hne (hh₁.1.symm.trans hh₂.1)

/-- Quadratic upper bound $\# U \le \sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2$
for every polygon $U \in \Gamma_1$ of a Brauer configuration $\Gamma$ on a finite angle type $H$. -/
theorem polygonSize_le_sum_m_mul_occ_sq [DecidableEq H] (Γ : BrauerConfiguration H)
    (U : Γ.Polygon) :
    Γ.polygonSize U ≤ ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 := by
  rw [← Γ.sum_vertex_occ_eq_polygonSize U]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases h0 : Γ.occ w U = 0
  · simp [h0]
  · calc Γ.occ w U = 1 * (Γ.occ w U * 1) := by ring
      _ ≤ Γ.m w * (Γ.occ w U * Γ.occ w U) :=
          Nat.mul_le_mul (Γ.m_pos w) (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero h0))
      _ = Γ.m w * Γ.occ w U ^ 2 := by ring

/-- Exact polygon partition identity $\sum_{U \in \Gamma_1} \# U = |H|$ on a finite angle type
$H$. -/
theorem sum_polygonSize_eq_card (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    ∑ U : Γ.Polygon, Γ.polygonSize U = Fintype.card H := by
  classical
  simp_rw [Γ.polygonSize_def]
  rw [← Finset.card_biUnion, ← Finset.card_univ]
  · congr 1
    ext h
    simp
  · intro U₁ _ U₂ _ hne
    exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦
      hne (((Γ.mem_polygonFinset_iff).mp hh₁).symm.trans ((Γ.mem_polygonFinset_iff).mp hh₂))

/-- When every polygon of $\Gamma$ is an edge ($2$-gon), $|H| = 2 |\Gamma_1|$. -/
theorem card_eq_two_mul_card_polygon_of_forall_isEdge (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] (hedge : ∀ U : Γ.Polygon, Γ.IsEdge U) :
    Fintype.card H = 2 * Fintype.card Γ.Polygon := by
  rw [← Γ.sum_polygonSize_eq_card]
  simp_rw [fun U ↦ (Γ.isEdge_iff U).mp (hedge U)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- In any Brauer graph $\Gamma$ on a finite angle type $H$, the number of half-edges satisfies
$|H| = 2 |\Gamma_1|$. -/
theorem card_eq_two_mul_card_polygon (Γ : BrauerConfiguration H) [Γ.IsBrauerGraph]
    [DecidableRel Γ.ψ.r] :
    Fintype.card H = 2 * Fintype.card Γ.Polygon :=
  Γ.card_eq_two_mul_card_polygon_of_forall_isEdge Γ.isEdge_of_isBrauerGraph

end BrauerConfiguration

end OccurrenceAndValencySums

section RibbonGraphPermBridge

namespace BrauerConfiguration

private lemma sameCycle_iff_of_involutive {H : Type*} {τ : Equiv.Perm H}
    (hτ_inv : Function.Involutive τ) {h y : H} :
    τ.SameCycle h y ↔ y = h ∨ y = τ h := by
  have hnat : ∀ n : ℕ, (τ ^ n) h = h ∨ (τ ^ n) h = τ h := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h0 | h1
      · rw [h0]
        exact Or.inr rfl
      · rw [h1, hτ_inv h]
        exact Or.inl rfl
  have hinv_eq : τ⁻¹ = τ := by
    ext x
    exact τ.symm_apply_eq.mpr (hτ_inv x).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    rcases z with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hnat n
    · rw [zpow_negSucc, ← inv_pow, hinv_eq]
      exact hnat (n + 1)
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp⟩

/-- Construct a hypermap `BrauerConfiguration` on a non-empty half-edge type $H$ directly from
canonical `Mathlib` permutations $\sigma, \tau \in \mathrm{Perm}(H)$ where $\tau$ has no fixed
points ($\tau(h) \neq h$ for all $h \in H$), partitioning $H$ into $\tau$-cycles via
`Equiv.Perm.SameCycle.setoid` $\tau$ with positive vertex multiplicity map $\mathfrak{m}$. When
$\tau$ is a fixed-point-free involution, this recovers Tutte's ribbon-graph presentation of a
Brauer graph with edge-partner map $\overline{h} = \tau(h)$. -/
def ofPolygonPerm {H : Type*} [Nonempty H] (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w) :
    BrauerConfiguration H where
  σ := σ
  ψ := Equiv.Perm.SameCycle.setoid τ
  m := m
  nonempty_angle := inferInstance
  m_pos := hm
  exists_ne_ψ h := ⟨τ h, hτ_ne h, ⟨1, by simp⟩⟩

/-- Definitional unfolding of `BrauerConfiguration.ofPolygonPerm`. -/
lemma ofPolygonPerm_def {H : Type*} [Nonempty H] (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w) :
    ofPolygonPerm σ τ hτ_ne m hm =
      { σ := σ
        ψ := Equiv.Perm.SameCycle.setoid τ
        m := m
        nonempty_angle := inferInstance
        m_pos := hm
        exists_ne_ψ := fun h ↦ ⟨τ h, hτ_ne h, ⟨1, by simp⟩⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.ofPolygonPerm`. -/
@[simp, grind =]
lemma ofPolygonPerm_σ {H : Type*} [Nonempty H] (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w) :
    (ofPolygonPerm σ τ hτ_ne m hm).σ = σ :=
  rfl

/-- Polygon partition projection of `BrauerConfiguration.ofPolygonPerm`. -/
@[simp, grind =]
lemma ofPolygonPerm_ψ {H : Type*} [Nonempty H] (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w) :
    (ofPolygonPerm σ τ hτ_ne m hm).ψ = Equiv.Perm.SameCycle.setoid τ :=
  rfl

/-- Vertex multiplicity projection of `BrauerConfiguration.ofPolygonPerm`. -/
@[simp, grind =]
lemma ofPolygonPerm_m {H : Type*} [Nonempty H] (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w) :
    (ofPolygonPerm σ τ hτ_ne m hm).m = m :=
  rfl

/-- If $\sigma \in \mathrm{Perm}(H)$ has no fixed points, then `BrauerConfiguration.ofPolygonPerm`
is nondegenerate for any fixed-point-free $\tau$ and positive multiplicity map $\mathfrak{m}$. -/
theorem isNondegenerate_ofPolygonPerm_of_apply_ne {H : Type*} [Nonempty H]
    (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hσ_ne : ∀ h : H, σ h ≠ h) :
    (ofPolygonPerm σ τ hτ_ne m hm).IsNondegenerate :=
  isNondegenerate_of_forall_not_isTruncated _ fun w ↦ by
    obtain ⟨h, rfl⟩ := (ofPolygonPerm σ τ hτ_ne m hm).s_surjective w
    exact not_isTruncated_of_apply_ne (hσ_ne h)

/-- When $\tau \in \mathrm{Perm}(H)$ is a fixed-point-free involution on a finite non-empty type
$H$, every polygon of `BrauerConfiguration.ofPolygonPerm` is an edge ($2$-gon). -/
theorem isEdge_ofPolygonPerm_of_involutive {H : Type*} [Fintype H] [Nonempty H]
    (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hτ_inv : Function.Involutive τ)
    (U : (ofPolygonPerm σ τ hτ_ne m hm).Polygon) :
    (ofPolygonPerm σ τ hτ_ne m hm).IsEdge U := by
  classical
  let Γ := ofPolygonPerm σ τ hτ_ne m hm
  obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
  rw [isEdge_iff, polygonSize_def]
  have hset : Γ.polygonFinset (Γ.polygonOf h) = {h, τ h} := by
    ext y
    simp only [mem_polygonFinset_iff, polygonOf_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hy ↦ (sameCycle_iff_of_involutive hτ_inv).mp hy.symm,
      fun hy ↦ ((sameCycle_iff_of_involutive hτ_inv).mpr hy).symm⟩
  rw [hset]
  exact Finset.card_pair (hτ_ne h).symm

/-- When $\tau \in \mathrm{Perm}(H)$ is a fixed-point-free involution on a finite non-empty type
$H$, the edge-partner map `BrauerConfiguration.partner` of `BrauerConfiguration.ofPolygonPerm`
agrees pointwise with $\tau$. -/
@[simp, grind =]
theorem partner_ofPolygonPerm_of_involutive {H : Type*} [Fintype H] [Nonempty H]
    (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hτ_inv : Function.Involutive τ) (h : H) :
    (ofPolygonPerm σ τ hτ_ne m hm).partner h = τ h := by
  let Γ := ofPolygonPerm σ τ hτ_ne m hm
  have hedge : Γ.IsEdge (Γ.polygonOf h) :=
    isEdge_ofPolygonPerm_of_involutive σ τ hτ_ne m hm hτ_inv (Γ.polygonOf h)
  have hpol : Γ.polygonOf (τ h) = Γ.polygonOf h :=
    (Γ.polygonOf_eq_iff).mpr ⟨-1, by simp⟩
  exact (hedge.eq_partner_of_ne hpol (hτ_ne h)).symm

/-- When $\tau \in \mathrm{Perm}(H)$ is a fixed-point-free involution and $\sigma \in
\mathrm{Perm}(H)$ has no fixed points on a finite non-empty type $H$,
`BrauerConfiguration.ofPolygonPerm` is a Brauer graph (`BrauerConfiguration.IsBrauerGraph`). -/
theorem isBrauerGraph_ofPolygonPerm_of_involutive {H : Type*} [Fintype H] [Nonempty H]
    (σ τ : Equiv.Perm H) (hτ_ne : ∀ h : H, τ h ≠ h)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hτ_inv : Function.Involutive τ) (hσ_ne : ∀ h : H, σ h ≠ h) :
    (ofPolygonPerm σ τ hτ_ne m hm).IsBrauerGraph :=
  { toIsNondegenerate := isNondegenerate_ofPolygonPerm_of_apply_ne σ τ hτ_ne m hm hσ_ne
    isEdge := isEdge_ofPolygonPerm_of_involutive σ τ hτ_ne m hm hτ_inv }

end BrauerConfiguration

end RibbonGraphPermBridge

section ConcreteExamplesAndWitnesses

namespace BrauerConfiguration

/-- Minimal connected Brauer graph on $H = \mathrm{Fin}\, 2$ consisting of a single self-folded
edge (loop) incident to one vertex of valency $2$ and multiplicity $1$. -/
def loopBrauerGraph : BrauerConfiguration (Fin 2) where
  σ := Equiv.swap 0 1
  ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  m := fun _ ↦ 1
  nonempty_angle := ⟨0⟩
  m_pos _ := Nat.zero_lt_one
  exists_ne_ψ h := ⟨1 - h, by fin_cases h <;> decide, trivial⟩

/-- Definitional unfolding of `BrauerConfiguration.loopBrauerGraph`. -/
lemma loopBrauerGraph_def :
    loopBrauerGraph =
      { σ := Equiv.swap 0 1
        ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
        m := fun _ ↦ 1
        nonempty_angle := ⟨0⟩
        m_pos := fun _ ↦ Nat.zero_lt_one
        exists_ne_ψ := fun h ↦ ⟨1 - h, by fin_cases h <;> decide, trivial⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.loopBrauerGraph`. -/
@[simp, grind =]
lemma loopBrauerGraph_σ : loopBrauerGraph.σ = Equiv.swap 0 1 :=
  rfl

/-- Vertex multiplicity projection of `BrauerConfiguration.loopBrauerGraph`. -/
@[simp, grind =]
lemma loopBrauerGraph_m (w : loopBrauerGraph.Vertex) : loopBrauerGraph.m w = 1 :=
  rfl

/-- Every vertex of `loopBrauerGraph` equals the orbit of $0$. -/
theorem loopBrauerGraph_s_eq (h : Fin 2) : loopBrauerGraph.s h = loopBrauerGraph.s 0 := by
  fin_cases h
  · rfl
  · exact (loopBrauerGraph.s_eq_iff).mpr ⟨1, by decide⟩

/-- Every polygon of `loopBrauerGraph` equals the polygon of $0$. -/
theorem loopBrauerGraph_polygonOf_eq (h : Fin 2) :
    loopBrauerGraph.polygonOf h = loopBrauerGraph.polygonOf 0 :=
  (loopBrauerGraph.polygonOf_eq_iff).mpr trivial

/-- The unique vertex of `loopBrauerGraph` has valency $2$. -/
theorem loopBrauerGraph_valency : loopBrauerGraph.valency (loopBrauerGraph.s 0) = 2 := by
  rw [loopBrauerGraph.valency_eq_card_vertexFinset]
  have hset : loopBrauerGraph.vertexFinset (loopBrauerGraph.s 0) = Finset.univ := by
    ext h
    simp [loopBrauerGraph_s_eq]
  rw [hset, Finset.card_fin]

/-- The unique vertex of `loopBrauerGraph` is non-truncated. -/
theorem not_isTruncated_loopBrauerGraph :
    ¬ loopBrauerGraph.IsTruncated (loopBrauerGraph.s 0) := by
  rw [BrauerConfiguration.isTruncated_iff, loopBrauerGraph_valency]
  decide

/-- The unique polygon of `loopBrauerGraph` is an edge ($2$-gon). -/
theorem isEdge_loopBrauerGraph (U : loopBrauerGraph.Polygon) : loopBrauerGraph.IsEdge U := by
  obtain ⟨h, rfl⟩ := loopBrauerGraph.exists_polygonOf_eq U
  rw [loopBrauerGraph_polygonOf_eq h, BrauerConfiguration.isEdge_iff,
    BrauerConfiguration.polygonSize_def]
  have hset : loopBrauerGraph.polygonFinset (loopBrauerGraph.polygonOf 0) = Finset.univ := by
    ext x
    simp [loopBrauerGraph_polygonOf_eq]
  rw [hset, Finset.card_fin]

/-- The unique polygon of `loopBrauerGraph` is self-folded ($\mathrm{occ}(w, U) = 2 \ge 2$). -/
theorem isSelfFolded_loopBrauerGraph :
    loopBrauerGraph.IsSelfFolded (loopBrauerGraph.polygonOf 0) :=
  (loopBrauerGraph.isSelfFolded_iff_exists_ne _).mpr
    ⟨0, 1, by decide, rfl, loopBrauerGraph_polygonOf_eq 1, (loopBrauerGraph_s_eq 1).symm⟩

/-- `loopBrauerGraph` is a nondegenerate Brauer configuration. -/
instance instIsNondegenerateLoopBrauerGraph : loopBrauerGraph.IsNondegenerate where
  exists_not_isTruncated U := by
    obtain ⟨h, rfl⟩ := loopBrauerGraph.exists_polygonOf_eq U
    exact ⟨0, (loopBrauerGraph_polygonOf_eq h).symm, not_isTruncated_loopBrauerGraph⟩

/-- `loopBrauerGraph` is a Brauer graph (`BrauerConfiguration.IsBrauerGraph`). -/
instance instIsBrauerGraphLoopBrauerGraph : loopBrauerGraph.IsBrauerGraph where
  isEdge := isEdge_loopBrauerGraph

/-- `loopBrauerGraph` is connected (`BrauerConfiguration.IsConnected`). -/
instance instIsConnectedLoopBrauerGraph : loopBrauerGraph.IsConnected where
  angleStep_reflTransGen h₁ h₂ := by
    refine Relation.ReflTransGen.single (Or.inr ?_)
    rw [loopBrauerGraph_polygonOf_eq h₁, loopBrauerGraph_polygonOf_eq h₂]

/-- `loopBrauerGraph` is multiplicity-free (`BrauerConfiguration.IsMultiplicityFree`). -/
instance instIsMultiplicityFreeLoopBrauerGraph : loopBrauerGraph.IsMultiplicityFree where
  m_eq_one _ := rfl

/-- Connected Brauer graph on $H = \mathrm{Fin}\, 2$ with $\sigma = 1$, a single non-self-folded
edge $\{0, 1\}$, a non-truncated external vertex $s(0)$ ($\mathfrak{m} = 2$, $\mathrm{val} = 1$),
and a truncated vertex $s(1)$ ($\mathfrak{m} = 1$, $\mathrm{val} = 1$). -/
def intervalBrauerGraph : BrauerConfiguration (Fin 2) where
  σ := 1
  ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  m := Quotient.lift (fun h : Fin 2 ↦ if h = 0 then 2 else 1) fun a b hab ↦ by
    rcases hab with ⟨k, rfl⟩
    simp
  nonempty_angle := ⟨0⟩
  m_pos w := by
    obtain ⟨h, rfl⟩ := Quotient.mk_surjective w
    fin_cases h <;> decide
  exists_ne_ψ h := ⟨1 - h, by fin_cases h <;> decide, trivial⟩

/-- Definitional unfolding of `BrauerConfiguration.intervalBrauerGraph`. -/
lemma intervalBrauerGraph_def :
    intervalBrauerGraph =
      { σ := 1
        ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
        m := Quotient.lift (fun h : Fin 2 ↦ if h = 0 then 2 else 1) fun a b hab ↦ by
          rcases hab with ⟨k, rfl⟩; simp
        nonempty_angle := ⟨0⟩
        m_pos := fun w ↦ by obtain ⟨h, rfl⟩ := Quotient.mk_surjective w; fin_cases h <;> decide
        exists_ne_ψ := fun h ↦ ⟨1 - h, by fin_cases h <;> decide, trivial⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.intervalBrauerGraph`. -/
@[simp, grind =]
lemma intervalBrauerGraph_σ : intervalBrauerGraph.σ = 1 :=
  rfl

/-- Vertex multiplicity of `BrauerConfiguration.intervalBrauerGraph` at $s(h)$. -/
@[simp, grind =]
lemma intervalBrauerGraph_m_s (h : Fin 2) :
    intervalBrauerGraph.m (intervalBrauerGraph.s h) = if h = 0 then 2 else 1 :=
  rfl

private lemma intervalBrauerGraph_valency (h : Fin 2) :
    intervalBrauerGraph.valency (intervalBrauerGraph.s h) = 1 := by
  rw [intervalBrauerGraph.valency_eq_card_vertexFinset]
  have hset : intervalBrauerGraph.vertexFinset (intervalBrauerGraph.s h) = {h} := by
    ext x
    simp only [BrauerConfiguration.mem_vertexFinset_iff, Finset.mem_singleton,
      BrauerConfiguration.s_eq_iff, intervalBrauerGraph_σ]
    exact ⟨fun ⟨k, hk⟩ ↦ by simpa using hk, fun hx ↦ hx ▸ Equiv.Perm.SameCycle.rfl⟩
  rw [hset, Finset.card_singleton]

/-- In `intervalBrauerGraph`, the vertex of $1$ is truncated ($\mathfrak{m} = 1$,
$\mathrm{val} = 1$). -/
theorem isTruncated_intervalBrauerGraph_one :
    intervalBrauerGraph.IsTruncated (intervalBrauerGraph.s 1) := by
  rw [BrauerConfiguration.isTruncated_iff, intervalBrauerGraph_valency]
  rfl

/-- In `intervalBrauerGraph`, the vertex of $0$ is non-truncated ($\mathfrak{m} = 2$). -/
theorem not_isTruncated_intervalBrauerGraph_zero :
    ¬ intervalBrauerGraph.IsTruncated (intervalBrauerGraph.s 0) := by
  rw [BrauerConfiguration.isTruncated_iff]
  have hm : intervalBrauerGraph.m (intervalBrauerGraph.s 0) = 2 := rfl
  have hv := intervalBrauerGraph.valency_pos (intervalBrauerGraph.s 0)
  rw [hm]
  omega

/-- The unique polygon of `intervalBrauerGraph` is not self-folded. -/
theorem not_isSelfFolded_intervalBrauerGraph :
    ¬ intervalBrauerGraph.IsSelfFolded (intervalBrauerGraph.polygonOf 0) := by
  rw [BrauerConfiguration.isSelfFolded_iff_exists_ne]
  rintro ⟨h₁, h₂, hne, _, _, hs⟩
  rw [BrauerConfiguration.s_eq_iff, intervalBrauerGraph_σ] at hs
  rcases hs with ⟨k, hk⟩
  have heq : h₁ = h₂ := by simpa using hk
  exact hne heq

/-- `intervalBrauerGraph` is a nondegenerate Brauer configuration. -/
instance instIsNondegenerateIntervalBrauerGraph : intervalBrauerGraph.IsNondegenerate where
  exists_not_isTruncated U := by
    obtain ⟨h, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq U
    exact ⟨0, (intervalBrauerGraph.polygonOf_eq_iff).mpr trivial,
      not_isTruncated_intervalBrauerGraph_zero⟩

/-- `intervalBrauerGraph` is a Brauer graph (`BrauerConfiguration.IsBrauerGraph`). -/
instance instIsBrauerGraphIntervalBrauerGraph : intervalBrauerGraph.IsBrauerGraph where
  isEdge U := by
    obtain ⟨h, rfl⟩ := intervalBrauerGraph.exists_polygonOf_eq U
    have hp : ∀ x : Fin 2, intervalBrauerGraph.polygonOf x = intervalBrauerGraph.polygonOf h :=
      fun _ ↦ (intervalBrauerGraph.polygonOf_eq_iff).mpr trivial
    rw [BrauerConfiguration.isEdge_iff, BrauerConfiguration.polygonSize_def]
    have hset : intervalBrauerGraph.polygonFinset (intervalBrauerGraph.polygonOf h) =
        Finset.univ := by
      ext x
      simp [hp x]
    rw [hset, Finset.card_fin]

/-- `intervalBrauerGraph` is connected (`BrauerConfiguration.IsConnected`). -/
instance instIsConnectedIntervalBrauerGraph : intervalBrauerGraph.IsConnected where
  angleStep_reflTransGen _ _ :=
    Relation.ReflTransGen.single (Or.inr ((intervalBrauerGraph.polygonOf_eq_iff).mpr trivial))

/-- Connected nondegenerate Brauer configuration on $H = \mathrm{Fin}\, 3$ consisting of a single
$3$-gon around one vertex of valency $3$ and multiplicity $1$, witnessing a nondegenerate Brauer
configuration that is not a Brauer graph. -/
def triangleBrauerConfig : BrauerConfiguration (Fin 3) where
  σ := Equiv.swap 0 1 * Equiv.swap 1 2
  ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  m := fun _ ↦ 1
  nonempty_angle := ⟨0⟩
  m_pos _ := Nat.zero_lt_one
  exists_ne_ψ h := ⟨h + 1, by fin_cases h <;> decide, trivial⟩

/-- Definitional unfolding of `BrauerConfiguration.triangleBrauerConfig`. -/
lemma triangleBrauerConfig_def :
    triangleBrauerConfig =
      { σ := Equiv.swap 0 1 * Equiv.swap 1 2
        ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
        m := fun _ ↦ 1
        nonempty_angle := ⟨0⟩
        m_pos := fun _ ↦ Nat.zero_lt_one
        exists_ne_ψ := fun h ↦ ⟨h + 1, by fin_cases h <;> decide, trivial⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.triangleBrauerConfig`. -/
@[simp, grind =]
lemma triangleBrauerConfig_σ : triangleBrauerConfig.σ = Equiv.swap 0 1 * Equiv.swap 1 2 :=
  rfl

/-- Vertex multiplicity projection of `BrauerConfiguration.triangleBrauerConfig`. -/
@[simp, grind =]
lemma triangleBrauerConfig_m (w : triangleBrauerConfig.Vertex) : triangleBrauerConfig.m w = 1 :=
  rfl

/-- Every angle of `triangleBrauerConfig` lies at the same vertex orbit as $0$. -/
theorem triangleBrauerConfig_s_eq (h : Fin 3) :
    triangleBrauerConfig.s h = triangleBrauerConfig.s 0 := by
  fin_cases h
  · rfl
  · exact (triangleBrauerConfig.s_eq_iff).mpr ⟨2, by decide⟩
  · exact (triangleBrauerConfig.s_eq_iff).mpr ⟨1, by decide⟩

/-- The unique polygon of `triangleBrauerConfig` has size $3$ (a $3$-gon, not an edge). -/
theorem isNGon_three_triangleBrauerConfig :
    triangleBrauerConfig.IsNGon 3 (triangleBrauerConfig.polygonOf 0) := by
  rw [BrauerConfiguration.isNGon_iff, BrauerConfiguration.polygonSize_def]
  have hset : triangleBrauerConfig.polygonFinset (triangleBrauerConfig.polygonOf 0) =
      Finset.univ := by
    ext x
    simp only [BrauerConfiguration.mem_polygonFinset_iff, Finset.mem_univ, iff_true]
    exact (triangleBrauerConfig.polygonOf_eq_iff).mpr trivial
  rw [hset, Finset.card_fin]

/-- The unique polygon of `triangleBrauerConfig` is not an edge. -/
theorem not_isEdge_triangleBrauerConfig :
    ¬ triangleBrauerConfig.IsEdge (triangleBrauerConfig.polygonOf 0) := by
  rw [BrauerConfiguration.isEdge_iff]
  have h3 : triangleBrauerConfig.polygonSize (triangleBrauerConfig.polygonOf 0) = 3 :=
    isNGon_three_triangleBrauerConfig
  omega

/-- `triangleBrauerConfig` is a nondegenerate Brauer configuration
(`BrauerConfiguration.IsNondegenerate`). -/
instance instIsNondegenerateTriangleBrauerConfig : triangleBrauerConfig.IsNondegenerate :=
  BrauerConfiguration.isNondegenerate_of_forall_not_isTruncated _ fun w ↦ by
    obtain ⟨h, rfl⟩ := triangleBrauerConfig.s_surjective w
    exact BrauerConfiguration.not_isTruncated_of_apply_ne (by fin_cases h <;> decide)

/-- `triangleBrauerConfig` is connected (`BrauerConfiguration.IsConnected`). -/
instance instIsConnectedTriangleBrauerConfig : triangleBrauerConfig.IsConnected where
  angleStep_reflTransGen _ _ :=
    Relation.ReflTransGen.single (Or.inr ((triangleBrauerConfig.polygonOf_eq_iff).mpr trivial))

/-- `triangleBrauerConfig` is multiplicity-free (`BrauerConfiguration.IsMultiplicityFree`). -/
instance instIsMultiplicityFreeTriangleBrauerConfig : triangleBrauerConfig.IsMultiplicityFree where
  m_eq_one _ := rfl

/-- `triangleBrauerConfig` is not a Brauer graph (`¬ BrauerConfiguration.IsBrauerGraph`). -/
theorem not_isBrauerGraph_triangleBrauerConfig : ¬ triangleBrauerConfig.IsBrauerGraph :=
  fun h ↦ not_isEdge_triangleBrauerConfig (h.isEdge _)

/-- Disconnected Brauer graph on $H = \mathrm{Fin}\, 4$: disjoint union of two loops
$\{0, 1\}$ and $\{2, 3\}$. -/
def disconnectedTwoLoopsBrauerConfig : BrauerConfiguration (Fin 4) where
  σ := Equiv.swap 0 1 * Equiv.swap 2 3
  ψ := Setoid.ker (fun h : Fin 4 ↦ decide (h.val < 2))
  m := fun _ ↦ 1
  nonempty_angle := ⟨0⟩
  m_pos _ := Nat.zero_lt_one
  exists_ne_ψ h :=
    ⟨((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) h), by fin_cases h <;> decide,
      by fin_cases h <;> rfl⟩

/-- Definitional unfolding of `BrauerConfiguration.disconnectedTwoLoopsBrauerConfig`. -/
lemma disconnectedTwoLoopsBrauerConfig_def :
    disconnectedTwoLoopsBrauerConfig =
      { σ := Equiv.swap 0 1 * Equiv.swap 2 3
        ψ := Setoid.ker (fun h : Fin 4 ↦ decide (h.val < 2))
        m := fun _ ↦ 1
        nonempty_angle := ⟨0⟩
        m_pos := fun _ ↦ Nat.zero_lt_one
        exists_ne_ψ := fun h ↦
          ⟨((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) h), by fin_cases h <;> decide,
            by fin_cases h <;> rfl⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.disconnectedTwoLoopsBrauerConfig`. -/
@[simp, grind =]
lemma disconnectedTwoLoopsBrauerConfig_σ :
    disconnectedTwoLoopsBrauerConfig.σ = Equiv.swap 0 1 * Equiv.swap 2 3 :=
  rfl

/-- Vertex multiplicity projection of `BrauerConfiguration.disconnectedTwoLoopsBrauerConfig`. -/
@[simp, grind =]
lemma disconnectedTwoLoopsBrauerConfig_m (w : disconnectedTwoLoopsBrauerConfig.Vertex) :
    disconnectedTwoLoopsBrauerConfig.m w = 1 :=
  rfl

/-- `disconnectedTwoLoopsBrauerConfig` is a nondegenerate Brauer configuration. -/
instance instIsNondegenerateDisconnectedTwoLoopsBrauerConfig :
    disconnectedTwoLoopsBrauerConfig.IsNondegenerate :=
  BrauerConfiguration.isNondegenerate_of_forall_not_isTruncated _ fun w ↦ by
    obtain ⟨h, rfl⟩ := disconnectedTwoLoopsBrauerConfig.s_surjective w
    exact BrauerConfiguration.not_isTruncated_of_apply_ne (by fin_cases h <;> decide)

/-- `disconnectedTwoLoopsBrauerConfig` is a Brauer graph (`BrauerConfiguration.IsBrauerGraph`). -/
instance instIsBrauerGraphDisconnectedTwoLoopsBrauerConfig :
    disconnectedTwoLoopsBrauerConfig.IsBrauerGraph where
  isEdge U := by
    obtain ⟨h, rfl⟩ := disconnectedTwoLoopsBrauerConfig.exists_polygonOf_eq U
    rw [BrauerConfiguration.isEdge_iff, BrauerConfiguration.polygonSize_def]
    have heq : disconnectedTwoLoopsBrauerConfig.polygonFinset
        (disconnectedTwoLoopsBrauerConfig.polygonOf h) =
        Finset.univ.filter (fun x : Fin 4 ↦ decide (x.val < 2) = decide (h.val < 2)) := by
      ext x
      simp [BrauerConfiguration.mem_polygonFinset_iff, BrauerConfiguration.polygonOf_eq_iff,
        disconnectedTwoLoopsBrauerConfig]
    rw [heq]
    fin_cases h <;> decide

/-- `disconnectedTwoLoopsBrauerConfig` is multiplicity-free
(`BrauerConfiguration.IsMultiplicityFree`). -/
instance instIsMultiplicityFreeDisconnectedTwoLoopsBrauerConfig :
    disconnectedTwoLoopsBrauerConfig.IsMultiplicityFree where
  m_eq_one _ := rfl

/-- In `disconnectedTwoLoopsBrauerConfig`, angles in the same vertex orbit have equal `< 2`
boolean indicator `decide (h.val < 2)`. -/
theorem disconnectedTwoLoopsBrauerConfig_decide_lt_two_of_s_eq {h₁ h₂ : Fin 4}
    (hs : disconnectedTwoLoopsBrauerConfig.s h₁ = disconnectedTwoLoopsBrauerConfig.s h₂) :
    decide (h₁.val < 2) = decide (h₂.val < 2) := by
  have hinv : Function.Involutive disconnectedTwoLoopsBrauerConfig.σ := by
    intro x
    fin_cases x <;> decide
  rcases (BrauerConfiguration.sameCycle_iff_of_involutive hinv).mp
      ((disconnectedTwoLoopsBrauerConfig.s_eq_iff).mp hs) with rfl | rfl
  · rfl
  · fin_cases h₁ <;> rfl

/-- `disconnectedTwoLoopsBrauerConfig` is not connected (`¬ BrauerConfiguration.IsConnected`). -/
theorem not_isConnected_disconnectedTwoLoopsBrauerConfig :
    ¬ disconnectedTwoLoopsBrauerConfig.IsConnected :=
  disconnectedTwoLoopsBrauerConfig.not_isConnected_of_color
    (fun h : Fin 4 ↦ decide (h.val < 2))
    (fun _ _ ↦ disconnectedTwoLoopsBrauerConfig_decide_lt_two_of_s_eq)
    (fun _ _ hp ↦ (disconnectedTwoLoopsBrauerConfig.polygonOf_eq_iff).mp hp)
    (a := 0) (b := 2) (by decide)

/-- Degenerate single-edge Brauer configuration on $H = \mathrm{Fin}\, 2$ with $\sigma = 1$ and
$\mathfrak{m} \equiv 1$ (both vertices truncated, unpruned algebra $\widetilde{\Lambda}_\Gamma(k)
\cong k[\varepsilon] / (\varepsilon^2)$), witnessing that `BrauerConfiguration.IsNondegenerate` is
non-tautological on `BrauerConfiguration`. -/
def allTruncatedEdgeBrauerConfig : BrauerConfiguration (Fin 2) where
  σ := 1
  ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  m := fun _ ↦ 1
  nonempty_angle := ⟨0⟩
  m_pos _ := Nat.zero_lt_one
  exists_ne_ψ h := ⟨1 - h, by fin_cases h <;> decide, trivial⟩

/-- Definitional unfolding of `BrauerConfiguration.allTruncatedEdgeBrauerConfig`. -/
lemma allTruncatedEdgeBrauerConfig_def :
    allTruncatedEdgeBrauerConfig =
      { σ := 1
        ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
        m := fun _ ↦ 1
        nonempty_angle := ⟨0⟩
        m_pos := fun _ ↦ Nat.zero_lt_one
        exists_ne_ψ := fun h ↦ ⟨1 - h, by fin_cases h <;> decide, trivial⟩ } :=
  rfl

/-- Vertex permutation projection of `BrauerConfiguration.allTruncatedEdgeBrauerConfig`. -/
@[simp, grind =]
lemma allTruncatedEdgeBrauerConfig_σ : allTruncatedEdgeBrauerConfig.σ = 1 :=
  rfl

/-- Vertex multiplicity projection of `BrauerConfiguration.allTruncatedEdgeBrauerConfig`. -/
@[simp, grind =]
lemma allTruncatedEdgeBrauerConfig_m (w : allTruncatedEdgeBrauerConfig.Vertex) :
    allTruncatedEdgeBrauerConfig.m w = 1 :=
  rfl

/-- `allTruncatedEdgeBrauerConfig` is connected (`BrauerConfiguration.IsConnected`). -/
instance instIsConnectedAllTruncatedEdgeBrauerConfig :
    allTruncatedEdgeBrauerConfig.IsConnected where
  angleStep_reflTransGen _ _ :=
    Relation.ReflTransGen.single
      (Or.inr ((allTruncatedEdgeBrauerConfig.polygonOf_eq_iff).mpr trivial))

/-- `allTruncatedEdgeBrauerConfig` is multiplicity-free
(`BrauerConfiguration.IsMultiplicityFree`). -/
instance instIsMultiplicityFreeAllTruncatedEdgeBrauerConfig :
    allTruncatedEdgeBrauerConfig.IsMultiplicityFree where
  m_eq_one _ := rfl

/-- Every vertex of `allTruncatedEdgeBrauerConfig` is truncated. -/
theorem isTruncated_allTruncatedEdgeBrauerConfig (w : allTruncatedEdgeBrauerConfig.Vertex) :
    allTruncatedEdgeBrauerConfig.IsTruncated w := by
  obtain ⟨h, rfl⟩ := allTruncatedEdgeBrauerConfig.s_surjective w
  rw [BrauerConfiguration.isTruncated_iff, allTruncatedEdgeBrauerConfig_m, one_mul,
    allTruncatedEdgeBrauerConfig.valency_eq_card_vertexFinset]
  have hset : allTruncatedEdgeBrauerConfig.vertexFinset (allTruncatedEdgeBrauerConfig.s h) =
      {h} := by
    ext x
    simp only [BrauerConfiguration.mem_vertexFinset_iff, Finset.mem_singleton,
      BrauerConfiguration.s_eq_iff, allTruncatedEdgeBrauerConfig_σ]
    exact ⟨fun ⟨k, hk⟩ ↦ by simpa using hk, fun hx ↦ hx ▸ Equiv.Perm.SameCycle.rfl⟩
  rw [hset, Finset.card_singleton]

/-- `allTruncatedEdgeBrauerConfig` is not nondegenerate
(`¬ BrauerConfiguration.IsNondegenerate`). -/
theorem not_isNondegenerate_allTruncatedEdgeBrauerConfig :
    ¬ allTruncatedEdgeBrauerConfig.IsNondegenerate := by
  rintro ⟨hex⟩
  obtain ⟨h, _, hnt⟩ := hex (allTruncatedEdgeBrauerConfig.polygonOf 0)
  exact hnt (isTruncated_allTruncatedEdgeBrauerConfig _)

/-- `allTruncatedEdgeBrauerConfig` is not a Brauer graph (`¬ BrauerConfiguration.IsBrauerGraph`). -/
theorem not_isBrauerGraph_allTruncatedEdgeBrauerConfig :
    ¬ allTruncatedEdgeBrauerConfig.IsBrauerGraph :=
  fun h ↦ not_isNondegenerate_allTruncatedEdgeBrauerConfig h.toIsNondegenerate

/-- Connected multiplicity-free $2$-vertex, $2$-edge digon Brauer graph on $H = \mathrm{Fin}\, 4$
constructed via `BrauerConfiguration.ofPolygonPerm` from the involutions
$\sigma = (0\;2)(1\;3)$ and $\tau = (0\;1)(2\;3)$, jointly witnessing
`BrauerConfiguration.IsBrauerGraph`, `BrauerConfiguration.IsConnected`,
`BrauerConfiguration.IsMultiplicityFree`, `Nontrivial Vertex`, and `Nontrivial Polygon`. -/
def doubleEdgeBrauerGraph : BrauerConfiguration (Fin 4) :=
  BrauerConfiguration.ofPolygonPerm
    (Equiv.swap 0 2 * Equiv.swap 1 3)
    (Equiv.swap 0 1 * Equiv.swap 2 3)
    (by decide)
    (fun _ ↦ 1)
    (fun _ ↦ Nat.zero_lt_one)

/-- Definitional unfolding of `BrauerConfiguration.doubleEdgeBrauerGraph`. -/
lemma doubleEdgeBrauerGraph_def :
    doubleEdgeBrauerGraph =
      BrauerConfiguration.ofPolygonPerm
        (Equiv.swap 0 2 * Equiv.swap 1 3)
        (Equiv.swap 0 1 * Equiv.swap 2 3)
        (by decide)
        (fun _ ↦ 1)
        (fun _ ↦ Nat.zero_lt_one) :=
  rfl

/-- Two half-edges of `doubleEdgeBrauerGraph` share a vertex iff they lie in the same orbit of the
involution $(0\;2)(1\;3)$. -/
theorem doubleEdgeBrauerGraph_s_eq_iff (a b : Fin 4) :
    doubleEdgeBrauerGraph.s a = doubleEdgeBrauerGraph.s b ↔
      b = a ∨ b = (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) a := by
  rw [doubleEdgeBrauerGraph.s_eq_iff, doubleEdgeBrauerGraph_def, ofPolygonPerm_σ]
  exact sameCycle_iff_of_involutive fun x ↦ by fin_cases x <;> decide

/-- Two half-edges of `doubleEdgeBrauerGraph` lie in the same edge polygon iff they lie in the same
orbit of the involution $(0\;1)(2\;3)$. -/
theorem doubleEdgeBrauerGraph_polygonOf_eq_iff (a b : Fin 4) :
    doubleEdgeBrauerGraph.polygonOf a = doubleEdgeBrauerGraph.polygonOf b ↔
      b = a ∨ b = (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) a := by
  rw [doubleEdgeBrauerGraph.polygonOf_eq_iff, doubleEdgeBrauerGraph_def, ofPolygonPerm_ψ]
  exact sameCycle_iff_of_involutive fun x ↦ by fin_cases x <;> decide

/-- `doubleEdgeBrauerGraph` is a Brauer graph (`BrauerConfiguration.IsBrauerGraph`) via the
`Equiv.Perm` ribbon-graph bridge. -/
instance instIsBrauerGraphDoubleEdgeBrauerGraph : doubleEdgeBrauerGraph.IsBrauerGraph :=
  BrauerConfiguration.isBrauerGraph_ofPolygonPerm_of_involutive _ _ _ _ _
    (fun x ↦ by fin_cases x <;> decide) (by decide)

/-- `doubleEdgeBrauerGraph` is multiplicity-free (`BrauerConfiguration.IsMultiplicityFree`). -/
instance instIsMultiplicityFreeDoubleEdgeBrauerGraph :
    doubleEdgeBrauerGraph.IsMultiplicityFree where
  m_eq_one _ := rfl

/-- `doubleEdgeBrauerGraph` has at least two distinct vertices (`Nontrivial Vertex`). -/
instance instNontrivialVertexDoubleEdgeBrauerGraph : Nontrivial doubleEdgeBrauerGraph.Vertex :=
  ⟨⟨doubleEdgeBrauerGraph.s 0, doubleEdgeBrauerGraph.s 1, fun hs ↦
    absurd ((doubleEdgeBrauerGraph_s_eq_iff 0 1).mp hs) (by decide)⟩⟩

/-- `doubleEdgeBrauerGraph` has at least two distinct polygons (`Nontrivial Polygon`). -/
instance instNontrivialPolygonDoubleEdgeBrauerGraph : Nontrivial doubleEdgeBrauerGraph.Polygon :=
  ⟨⟨doubleEdgeBrauerGraph.polygonOf 0, doubleEdgeBrauerGraph.polygonOf 2, fun hp ↦
    absurd ((doubleEdgeBrauerGraph_polygonOf_eq_iff 0 2).mp hp) (by decide)⟩⟩

/-- `doubleEdgeBrauerGraph` is connected (`BrauerConfiguration.IsConnected`). -/
instance instIsConnectedDoubleEdgeBrauerGraph : doubleEdgeBrauerGraph.IsConnected := by
  have hfrom0 : ∀ h : Fin 4, Relation.ReflTransGen doubleEdgeBrauerGraph.AngleStep 0 h := by
    intro h
    fin_cases h
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single (Or.inr ((doubleEdgeBrauerGraph.polygonOf_eq_iff).mpr ?_))
      rw [doubleEdgeBrauerGraph_def, BrauerConfiguration.ofPolygonPerm_ψ]
      exact ⟨1, by decide⟩
    · refine Relation.ReflTransGen.single (Or.inl ((doubleEdgeBrauerGraph.s_eq_iff).mpr ?_))
      rw [doubleEdgeBrauerGraph_def, BrauerConfiguration.ofPolygonPerm_σ]
      exact ⟨1, by decide⟩
    · refine Relation.ReflTransGen.tail (b := 1)
        (Relation.ReflTransGen.single (Or.inr ((doubleEdgeBrauerGraph.polygonOf_eq_iff).mpr ?_)))
        (Or.inl ((doubleEdgeBrauerGraph.s_eq_iff).mpr ?_))
      · rw [doubleEdgeBrauerGraph_def, BrauerConfiguration.ofPolygonPerm_ψ]
        exact ⟨1, by decide⟩
      · rw [doubleEdgeBrauerGraph_def, BrauerConfiguration.ofPolygonPerm_σ]
        exact ⟨1, by decide⟩
  have hto0 : ∀ h : Fin 4, Relation.ReflTransGen doubleEdgeBrauerGraph.AngleStep h 0 := by
    intro h
    have hf := hfrom0 h
    induction hf with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih
  exact ⟨fun h₁ h₂ ↦ Relation.ReflTransGen.trans (hto0 h₁) (hfrom0 h₂)⟩

/-- In `intervalBrauerGraph`, the vertex of $0$ is external ($\mathrm{val} = 1$) while having
multiplicity $2$ (hence external without being truncated). -/
theorem isExternal_intervalBrauerGraph_zero :
    intervalBrauerGraph.IsExternal (intervalBrauerGraph.s 0) :=
  (BrauerConfiguration.isExternal_iff _ _).mpr (intervalBrauerGraph_valency 0)

/-- In `loopBrauerGraph`, the unique vertex is not external ($\mathrm{val} = 2$). -/
theorem not_isExternal_loopBrauerGraph :
    ¬ loopBrauerGraph.IsExternal (loopBrauerGraph.s 0) := by
  rw [BrauerConfiguration.isExternal_iff, loopBrauerGraph_valency]
  decide

/-- `intervalBrauerGraph` is not multiplicity-free (`¬ BrauerConfiguration.IsMultiplicityFree`). -/
theorem not_isMultiplicityFree_intervalBrauerGraph :
    ¬ intervalBrauerGraph.IsMultiplicityFree := by
  intro hmf
  have h0 : intervalBrauerGraph.m (intervalBrauerGraph.s 0) = 2 := rfl
  have h1 := hmf.m_eq_one (intervalBrauerGraph.s 0)
  omega

/-- Non-vacuity witness for `BrauerConfiguration.AngleStep`: in `loopBrauerGraph`, distinct angles
$0 \neq 1$ satisfy `BrauerConfiguration.AngleStep`. -/
theorem angleStep_loopBrauerGraph_zero_one : loopBrauerGraph.AngleStep 0 1 :=
  Or.inl (loopBrauerGraph_s_eq 1).symm

/-- Non-tautology witness for `BrauerConfiguration.AngleStep`: in
`disconnectedTwoLoopsBrauerConfig`, angles $0$ and $2$ do not satisfy
`BrauerConfiguration.AngleStep`. -/
theorem not_angleStep_disconnectedTwoLoopsBrauerConfig_zero_two :
    ¬ disconnectedTwoLoopsBrauerConfig.AngleStep 0 2 := by
  rintro (hs | hp)
  · exact absurd (disconnectedTwoLoopsBrauerConfig_decide_lt_two_of_s_eq hs) (by decide)
  · have h02 : decide ((0 : Fin 4).val < 2) = decide ((2 : Fin 4).val < 2) :=
      (disconnectedTwoLoopsBrauerConfig.polygonOf_eq_iff).mp hp
    exact absurd h02 (by decide)

end BrauerConfiguration

end ConcreteExamplesAndWitnesses
