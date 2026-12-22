module

public import Mathlib.GroupTheory.Goursat
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Subdirect Decompositions, Remak's Theorem, Goursat's Bijection, and Monolithic Quotients

Subdirect decompositions and quotient-intersection theory for arbitrary (possibly non-abelian)
groups: (1) `QuotientGroup.piMk'`, `QuotientGroup.piLiftMk`, binary and finite indexed
Remak–Chinese remainder theorems (`QuotientGroup.surjective_prodMk'_iff_sup_eq_top`,
`QuotientGroup.surjective_piMk'_iff_forall_sup_iInf_eq_top`), and the Klein four-group
counterexample; (2) Goursat's canonical isomorphism `Subgroup.goursatMulEquiv`, fibered-product
inverse `QuotientGroup.goursatSubgroup`, normality criterion `normal_goursatSubgroup_iff`,
and quotient isomorphism `QuotientGroup.quotientGoursatSubgroupMulEquiv`; (3)
`MonoidHom.IsSubdirectEmbedding`, `Group.monolith`, `Group.IsMonolithic`, Zorn separation
(`Group.exists_maximal_normal_notMem`), Birkhoff's subdirect representation
(`Group.isSubdirectEmbedding_birkhoffSubdirectHom`), and concrete witnesses.

## Main declarations

- `QuotientGroup.piMk'`, `QuotientGroup.piLiftMk`, `QuotientGroup.quotientiInfMulEquivRangePiMk`,
  `QuotientGroup.surjective_prodMk'_iff_sup_eq_top`,
  `QuotientGroup.quotientInfMulEquivProdOfSupEqTop`,
  `QuotientGroup.surjective_piMk'_iff_forall_sup_iInf_eq_top`,
  `QuotientGroup.quotientiInfMulEquivPiOfForallSupInfEqTop`,
  `QuotientGroup.not_surjective_piMk'_kleinFourSubgroups`.
- `Subgroup.goursatMulEquiv`, `Subgroup.mem_iff_goursatMulEquiv_mk_eq`,
  `Subgroup.eq_goursatMulEquiv_of_forall_mem`, `QuotientGroup.goursatSubgroup`,
  `QuotientGroup.normal_goursatSubgroup_iff`, `QuotientGroup.quotientGoursatSubgroupMulEquiv`.
- `MonoidHom.IsSubdirectEmbedding`, `Group.monolith`, `Group.IsMonolithic`,
  `QuotientGroup.isMonolithic_iff`, `Group.exists_maximal_normal_notMem`,
  `Group.MonolithicQuotientIndex`, `Group.birkhoffSubdirectHom`,
  `Group.isSubdirectEmbedding_birkhoffSubdirectHom`.

## References

* M. Shahryari, M. Rostami, *On profinite polyadic groups*, arXiv:2102.00694 (2021) (source
  licensed under CC0 1.0).
-/

@[expose] public section

universe u

/-! ### 1. Indexed Normal Intersections and the Remak–Chinese Remainder Theorem -/

namespace Subgroup

/-- An indexed intersection of normal subgroups of a group `G` is normal. -/
instance instNormalIInf {G : Type*} [Group G] {ι : Sort*} {N : ι → Subgroup G}
    [hN : ∀ i, (N i).Normal] : (⨅ i, N i).Normal := Subgroup.normal_iInf_normal hN
end Subgroup

namespace QuotientGroup
section IndexedIntersection
variable {G : Type*} [Group G] {ι : Type*} (N : ι → Subgroup G) [∀ i, (N i).Normal]

/-- Canonical product homomorphism `G →* ∀ i, G ⧸ N i` sending `g` to `(g : G ⧸ N i)`. -/
def piMk' : G →* ∀ i, G ⧸ N i := MonoidHom.pi fun i ↦ mk' (N i)

/-- Definitional unfolding of `QuotientGroup.piMk'`. -/
theorem piMk'_def : piMk' N = MonoidHom.pi (fun i ↦ mk' (N i)) := rfl

/-- Evaluating `QuotientGroup.piMk' N` at `g` and coordinate `i` yields `(g : G ⧸ N i)`. -/
@[simp, grind =] theorem piMk'_apply (g : G) (i : ι) : piMk' N g i = (g : G ⧸ N i) := rfl

/-- The kernel of `QuotientGroup.piMk' N` is the intersection `⨅ i, N i`. -/
@[simp] theorem ker_piMk' : (piMk' N).ker = ⨅ i, N i := by
  ext g; simp [Subgroup.mem_iInf, funext_iff, QuotientGroup.eq_one_iff]

/-- Injective group homomorphism `G ⧸ (⨅ i, N i) →* ∀ i, G ⧸ N i` descending `piMk' N`. -/
def piLiftMk : G ⧸ (⨅ i, N i) →* ∀ i, G ⧸ N i :=
  lift (⨅ i, N i) (piMk' N) fun _ hg ↦ (ker_piMk' N).symm ▸ hg

/-- Definitional unfolding of `QuotientGroup.piLiftMk`. -/
theorem piLiftMk_def :
    piLiftMk N = lift (⨅ i, N i) (piMk' N) (fun _ hg ↦ (ker_piMk' N).symm ▸ hg) := rfl

/-- Evaluating `QuotientGroup.piLiftMk N` on a coset `(g : G ⧸ (⨅ i, N i))`. -/
@[simp, grind =] theorem piLiftMk_mk (g : G) :
    piLiftMk N (g : G ⧸ (⨅ i, N i)) = piMk' N g := rfl

/-- The descended homomorphism `QuotientGroup.piLiftMk N` is injective. -/
theorem piLiftMk_injective : Function.Injective (piLiftMk N) :=
  (injective_lift_iff (⨅ i, N i) (piMk' N) _).mpr (ker_piMk' N).symm

/-- Canonical group isomorphism between `G ⧸ (⨅ i, N i)` and `(piMk' N).range`. -/
noncomputable def quotientiInfMulEquivRangePiMk : G ⧸ (⨅ i, N i) ≃* (piMk' N).range :=
  (quotientMulEquivOfEq (ker_piMk' N).symm).trans (quotientKerEquivRange (piMk' N))

/-- Definitional unfolding of `QuotientGroup.quotientiInfMulEquivRangePiMk`. -/
theorem quotientiInfMulEquivRangePiMk_def :
    quotientiInfMulEquivRangePiMk N =
      (quotientMulEquivOfEq (ker_piMk' N).symm).trans (quotientKerEquivRange (piMk' N)) := rfl

/-- Evaluating `QuotientGroup.quotientiInfMulEquivRangePiMk N` on a coset representative `g`. -/
@[simp, grind =] theorem coe_quotientiInfMulEquivRangePiMk_mk (g : G) :
    (quotientiInfMulEquivRangePiMk N (g : G ⧸ (⨅ i, N i)) : ∀ i, G ⧸ N i) = piMk' N g := rfl

/-- Evaluating the inverse of `QuotientGroup.quotientiInfMulEquivRangePiMk N` on `piMk' N g`. -/
@[simp] theorem quotientiInfMulEquivRangePiMk_symm_apply (g : G) :
    (quotientiInfMulEquivRangePiMk N).symm ⟨piMk' N g, g, rfl⟩ = (g : G ⧸ (⨅ i, N i)) :=
  (quotientiInfMulEquivRangePiMk N).injective <| Subtype.ext <| by
    rw [MulEquiv.apply_symm_apply, coe_quotientiInfMulEquivRangePiMk_mk]
end IndexedIntersection
section BinaryRemak
variable {G : Type*} [Group G] {M N : Subgroup G} [M.Normal] [N.Normal]

/-- Binary Remak–Chinese remainder surjectivity criterion: `(mk' M).prod (mk' N)` is surjective if
and only if `M ⊔ N = ⊤`. -/
theorem surjective_prodMk'_iff_sup_eq_top :
    Function.Surjective ((mk' M).prod (mk' N)) ↔ M ⊔ N = ⊤ := by
  constructor
  · intro hsurj; refine top_unique fun y _ ↦ ?_
    obtain ⟨x, hx⟩ := hsurj (1, (y : G ⧸ N))
    rw [MonoidHom.prod_apply, Prod.mk.injEq] at hx
    have hmul : x * (x⁻¹ * y) ∈ M ⊔ N := (M ⊔ N).mul_mem
      (Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff x).mp hx.1))
      (Subgroup.mem_sup_right (QuotientGroup.eq.mp hx.2))
    rwa [mul_inv_cancel_left] at hmul
  · intro hMN ⟨qa, qb⟩
    obtain ⟨a, rfl⟩ := mk_surjective qa; obtain ⟨b, rfl⟩ := mk_surjective qb
    obtain ⟨m, hm, n, hn, hmn⟩ :=
      (Subgroup.mem_sup_of_right_le_normalizer_left Subgroup.le_normalizer_of_normal).mp
        (hMN ▸ Subgroup.mem_top (a⁻¹ * b))
    have hbn : a * m = b * n⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, hmn, mul_inv_cancel_left]
    refine ⟨a * m, ?_⟩; rw [MonoidHom.prod_apply, Prod.mk.injEq]; refine ⟨?_, ?_⟩
    · rw [mk'_apply, QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right, inv_mem_iff]; exact hm
    · rw [hbn, mk'_apply, QuotientGroup.eq, mul_inv_rev, inv_inv, inv_mul_cancel_right]; exact hn

/-- Binary Remak–Chinese remainder isomorphism `G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N)` (`M ⊔ N = ⊤`). -/
noncomputable def quotientInfMulEquivProdOfSupEqTop (hMN : M ⊔ N = ⊤) :
    G ⧸ (M ⊓ N) ≃* (G ⧸ M) × (G ⧸ N) :=
  liftEquiv (M ⊓ N) (surjective_prodMk'_iff_sup_eq_top.mpr hMN)
    (by rw [MonoidHom.ker_prod, ker_mk', ker_mk'])

/-- Evaluating `QuotientGroup.quotientInfMulEquivProdOfSupEqTop` on a coset `(g : G ⧸ (M ⊓ N))`. -/
@[simp, grind =] theorem quotientInfMulEquivProdOfSupEqTop_mk (hMN : M ⊔ N = ⊤) (g : G) :
    quotientInfMulEquivProdOfSupEqTop hMN (g : G ⧸ (M ⊓ N)) = ((g : G ⧸ M), (g : G ⧸ N)) := rfl

/-- Evaluating the inverse of `QuotientGroup.quotientInfMulEquivProdOfSupEqTop` on a diagonal pair
of cosets. -/
@[simp] theorem quotientInfMulEquivProdOfSupEqTop_symm_apply (hMN : M ⊔ N = ⊤) (g : G) :
    (quotientInfMulEquivProdOfSupEqTop hMN).symm ((g : G ⧸ M), (g : G ⧸ N)) =
      (g : G ⧸ (M ⊓ N)) :=
  (quotientInfMulEquivProdOfSupEqTop hMN).injective <| by
    rw [MulEquiv.apply_symm_apply, quotientInfMulEquivProdOfSupEqTop_mk]
end BinaryRemak
section FiniteRemak
variable {G : Type*} [Group G] {ι : Type*} [Finite ι] {N : ι → Subgroup G} [∀ i, (N i).Normal]

/-- Finite indexed Remak–Chinese remainder surjectivity characterization: for finite `ι`,
`piMk' N` is surjective iff `∀ i, N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) = ⊤`. -/
theorem surjective_piMk'_iff_forall_sup_iInf_eq_top :
    Function.Surjective (piMk' N) ↔ ∀ i, N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) = ⊤ := by
  classical
  constructor
  · intro hsurj i; refine top_unique fun y _ ↦ ?_
    obtain ⟨x, hx⟩ := hsurj fun j ↦ if j = i then 1 else (y : G ⧸ N j)
    have hxi : x ∈ N i := (QuotientGroup.eq_one_iff x).mp (by simpa using congrFun hx i)
    have hxy : x⁻¹ * y ∈ ⨅ (j : ι) (_ : j ≠ i), N j := by
      simp only [Subgroup.mem_iInf]
      exact fun j hji ↦ QuotientGroup.eq.mp (by simpa [hji] using congrFun hx j)
    have hmul : x * (x⁻¹ * y) ∈ N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) :=
      (N i ⊔ _).mul_mem (Subgroup.mem_sup_left hxi) (Subgroup.mem_sup_right hxy)
    rwa [mul_inv_cancel_left] at hmul
  · intro hN t; cases nonempty_fintype ι
    choose a ha using fun i ↦ mk_surjective (t i)
    have hfac : ∀ i, ∃ c ∈ (⨅ (j : ι) (_ : j ≠ i), N j), ∃ n ∈ N i, c * n = a i := fun i ↦
      (Subgroup.mem_sup_of_right_le_normalizer_left Subgroup.le_normalizer_of_normal).mp
        (by rw [sup_comm, hN i]; exact Subgroup.mem_top (a i))
    choose c hc n hn hcn using hfac
    let L : List ι := (Finset.univ : Finset ι).toList
    refine ⟨(L.map c).prod, funext fun k ↦ ?_⟩
    rw [piMk'_apply, ← mk'_apply, map_list_prod, List.map_map]
    have hck : mk' (N k) (c k) = t k := by
      have hni : mk' (N k) (n k) = 1 := (QuotientGroup.eq_one_iff (n k)).mpr (hn k)
      calc mk' (N k) (c k) = mk' (N k) (c k) * mk' (N k) (n k) := by rw [hni, mul_one]
        _ = mk' (N k) (c k * n k) := (map_mul (mk' (N k)) (c k) (n k)).symm
        _ = t k := by rw [hcn k, mk'_apply, ha k]
    have hother : ∀ i, i ≠ k → i ∈ L → (mk' (N k) ∘ c) i = 1 := fun i hik _ ↦
      (QuotientGroup.eq_one_iff (c i)).mpr
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (hc i) k) hik.symm)
    rw [List.prod_map_eq_pow_single k (mk' (N k) ∘ c) hother,
      List.count_eq_one_of_mem (Finset.nodup_toList Finset.univ)
        (Finset.mem_toList.mpr (Finset.mem_univ k)),
      pow_one]
    exact hck

/-- Finite indexed Remak–Chinese remainder isomorphism `G ⧸ (⨅ i, N i) ≃* ∀ i, G ⧸ N i`. -/
noncomputable def quotientiInfMulEquivPiOfForallSupInfEqTop
    (hN : ∀ i, N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) = ⊤) :
    G ⧸ (⨅ i, N i) ≃* ∀ i, G ⧸ N i :=
  liftEquiv (⨅ i, N i) (surjective_piMk'_iff_forall_sup_iInf_eq_top.mpr hN) (ker_piMk' N).symm

/-- Evaluating `QuotientGroup.quotientiInfMulEquivPiOfForallSupInfEqTop` on a coset
`(g : G ⧸ (⨅ i, N i))`. -/
@[simp, grind =] theorem quotientiInfMulEquivPiOfForallSupInfEqTop_mk
    (hN : ∀ i, N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) = ⊤) (g : G) :
    quotientiInfMulEquivPiOfForallSupInfEqTop hN (g : G ⧸ (⨅ i, N i)) = piMk' N g := rfl

/-- Evaluating the inverse of `QuotientGroup.quotientiInfMulEquivPiOfForallSupInfEqTop` on
`piMk' N g`. -/
@[simp] theorem quotientiInfMulEquivPiOfForallSupInfEqTop_symm_apply
    (hN : ∀ i, N i ⊔ (⨅ (j : ι) (_ : j ≠ i), N j) = ⊤) (g : G) :
    (quotientiInfMulEquivPiOfForallSupInfEqTop hN).symm (piMk' N g) = (g : G ⧸ (⨅ i, N i)) :=
  (quotientiInfMulEquivPiOfForallSupInfEqTop hN).injective <| by
    rw [MulEquiv.apply_symm_apply, quotientiInfMulEquivPiOfForallSupInfEqTop_mk]
end FiniteRemak
section KleinFourCounterexample

/-- The three order-two subgroups of `Multiplicative (ZMod 2 × ZMod 2)`: `0 ↦ C₂ × {1}`,
`1 ↦ {1} × C₂`, and `2 ↦ {(x, x) : x ∈ C₂}`. -/
def kleinFourSubgroups : Fin 3 → Subgroup (Multiplicative (ZMod 2 × ZMod 2))
  | 0 => (AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative.ker
  | 1 => (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative.ker
  | 2 => (AddMonoidHom.fst (ZMod 2) (ZMod 2) -
      AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative.ker

/-- Membership criterion for `QuotientGroup.kleinFourSubgroups 0` (`C₂ × {1}`). -/
@[simp] theorem mem_kleinFourSubgroups_zero {g : Multiplicative (ZMod 2 × ZMod 2)} :
    g ∈ kleinFourSubgroups 0 ↔ (Multiplicative.toAdd g).2 = 0 := Iff.rfl

/-- Membership criterion for `QuotientGroup.kleinFourSubgroups 1` (`{1} × C₂`). -/
@[simp] theorem mem_kleinFourSubgroups_one {g : Multiplicative (ZMod 2 × ZMod 2)} :
    g ∈ kleinFourSubgroups 1 ↔ (Multiplicative.toAdd g).1 = 0 := Iff.rfl

/-- Membership criterion for `QuotientGroup.kleinFourSubgroups 2` (the diagonal subgroup). -/
@[simp] theorem mem_kleinFourSubgroups_two {g : Multiplicative (ZMod 2 × ZMod 2)} :
    g ∈ kleinFourSubgroups 2 ↔ (Multiplicative.toAdd g).1 = (Multiplicative.toAdd g).2 := by
  change (Multiplicative.toAdd g).1 - (Multiplicative.toAdd g).2 = 0 ↔ _; exact sub_eq_zero

private lemma kleinFourSubgroups_sup_of_lt {i j : Fin 3} (hij : i < j) :
    kleinFourSubgroups i ⊔ kleinFourSubgroups j = ⊤ := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact top_unique fun g _ ↦ by
      have hg : g = Multiplicative.ofAdd ((Multiplicative.toAdd g).1, 0) *
          Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2) := by rw [← ofAdd_add]; simp
      exact hg ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left rfl) (Subgroup.mem_sup_right rfl)
  · exact top_unique fun g _ ↦ by
      let p := Multiplicative.toAdd g
      have hg : g = Multiplicative.ofAdd (p.1 - p.2, 0) * Multiplicative.ofAdd (p.2, p.2) := by
        rw [← ofAdd_add]; simp [p]
      exact hg ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left rfl)
        (Subgroup.mem_sup_right (mem_kleinFourSubgroups_two.mpr rfl))
  · exact top_unique fun g _ ↦ by
      let p := Multiplicative.toAdd g
      have hg : g = Multiplicative.ofAdd (0, p.2 - p.1) * Multiplicative.ofAdd (p.1, p.1) := by
        rw [← ofAdd_add]; simp [p]
      exact hg ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left rfl)
        (Subgroup.mem_sup_right (mem_kleinFourSubgroups_two.mpr rfl))

/-- Any two distinct subgroups in `QuotientGroup.kleinFourSubgroups` are comaximal. -/
theorem kleinFourSubgroups_sup_eq_top {i j : Fin 3} (hij : i ≠ j) :
    kleinFourSubgroups i ⊔ kleinFourSubgroups j = ⊤ :=
  hij.lt_or_gt.elim kleinFourSubgroups_sup_of_lt fun hji ↦
    sup_comm (kleinFourSubgroups i) (kleinFourSubgroups j) ▸ kleinFourSubgroups_sup_of_lt hji

/-- The intersection of `kleinFourSubgroups 1` and `kleinFourSubgroups 2` is trivial. -/
@[simp] theorem kleinFourSubgroups_one_inf_two :
    kleinFourSubgroups 1 ⊓ kleinFourSubgroups 2 = ⊥ :=
  eq_bot_iff.mpr fun g hg ↦ by
    rw [Subgroup.mem_inf, mem_kleinFourSubgroups_one, mem_kleinFourSubgroups_two] at hg
    exact Subgroup.mem_bot.mpr <| Multiplicative.toAdd.injective <|
      Prod.ext hg.1 (hg.2.symm.trans hg.1)

/-- Pairwise comaximality does not imply surjectivity of `piMk'` for three normal subgroups. -/
theorem not_surjective_piMk'_kleinFourSubgroups :
    ¬ Function.Surjective (piMk' kleinFourSubgroups) := by
  rw [surjective_piMk'_iff_forall_sup_iInf_eq_top]; intro hall
  have h0 := hall 0
  have hiInf : (⨅ (j : Fin 3) (_ : j ≠ 0), kleinFourSubgroups j) =
      kleinFourSubgroups 1 ⊓ kleinFourSubgroups 2 := by
    ext g; simp only [Subgroup.mem_iInf, Subgroup.mem_inf]
    exact ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩,
      fun ⟨h1, h2⟩ j hj0 ↦ by fin_cases j; exacts [absurd rfl hj0, h1, h2]⟩
  rw [hiInf, kleinFourSubgroups_one_inf_two, sup_bot_eq] at h0
  exact one_ne_zero <| mem_kleinFourSubgroups_zero.mp <|
    h0 ▸ Subgroup.mem_top (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))

/-- Three pairwise comaximal normal subgroups of `Multiplicative (ZMod 2 × ZMod 2)` with
non-surjective `piMk'`. -/
theorem exists_pairwise_sup_eq_top_and_not_surjective_piMk' :
    ∃ N : Fin 3 → Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      (∀ i j, i ≠ j → N i ⊔ N j = ⊤) ∧ ¬ Function.Surjective (piMk' N) :=
  ⟨kleinFourSubgroups, fun _ _ hij ↦ kleinFourSubgroups_sup_eq_top hij,
    not_surjective_piMk'_kleinFourSubgroups⟩
end KleinFourCounterexample
end QuotientGroup

/-! ### 2. Goursat's Canonical Quotient Isomorphism and Fibered-Product Bijection -/

namespace Subgroup
variable {G H : Type*} [Group G] [Group H] {I : Subgroup (G × H)}

/-- Goursat's canonical quotient isomorphism `G ⧸ I.goursatFst ≃* H ⧸ I.goursatSnd` for a subgroup
`I ≤ G × H` projecting surjectively onto both factors. -/
noncomputable def goursatMulEquiv (hI₁ : Function.Surjective (Prod.fst ∘ I.subtype))
    (hI₂ : Function.Surjective (Prod.snd ∘ I.subtype)) :
    have := normal_goursatFst hI₁
    have := normal_goursatSnd hI₂
    G ⧸ I.goursatFst ≃* H ⧸ I.goursatSnd := by
  have := normal_goursatFst hI₁; have := normal_goursatSnd hI₂
  exact (goursat_surjective hI₁ hI₂).choose

/-- Evaluation of `Subgroup.goursatMulEquiv` on `(g, h) ∈ I`. -/
theorem goursatMulEquiv_mk_of_mem (hI₁ : Function.Surjective (Prod.fst ∘ I.subtype))
    (hI₂ : Function.Surjective (Prod.snd ∘ I.subtype)) {g : G} {h : H} (hgh : (g, h) ∈ I) :
    goursatMulEquiv hI₁ hI₂ (QuotientGroup.mk g) = QuotientGroup.mk h := by
  have := normal_goursatFst hI₁; have := normal_goursatSnd hI₂
  have hmem : ((QuotientGroup.mk g : G ⧸ I.goursatFst),
      (QuotientGroup.mk h : H ⧸ I.goursatSnd)) ∈
      (((QuotientGroup.mk' I.goursatFst).prodMap (QuotientGroup.mk' I.goursatSnd)).comp
        I.subtype).range := ⟨⟨(g, h), hgh⟩, rfl⟩
  rw [(goursat_surjective hI₁ hI₂).choose_spec, MonoidHom.mem_graph] at hmem; exact hmem

/-- Goursat membership equivalence: `(g, h) ∈ I ↔ goursatMulEquiv hI₁ hI₂ (mk g) = mk h`. -/
theorem mem_iff_goursatMulEquiv_mk_eq (hI₁ : Function.Surjective (Prod.fst ∘ I.subtype))
    (hI₂ : Function.Surjective (Prod.snd ∘ I.subtype)) {g : G} {h : H} :
    (g, h) ∈ I ↔ goursatMulEquiv hI₁ hI₂ (QuotientGroup.mk g) = QuotientGroup.mk h := by
  refine ⟨goursatMulEquiv_mk_of_mem hI₁ hI₂, fun heq ↦ ?_⟩
  obtain ⟨⟨⟨g', h₀⟩, hmem₀⟩, hg'⟩ := hI₁ g
  dsimp only [Function.comp_apply, coe_subtype] at hg'; rw [← hg'] at heq ⊢
  have hh₀ : (QuotientGroup.mk h₀ : H ⧸ I.goursatSnd) = QuotientGroup.mk h := by
    rw [← goursatMulEquiv_mk_of_mem hI₁ hI₂ hmem₀, heq]
  simpa [Prod.mul_def] using I.mul_mem hmem₀ (mem_goursatSnd.mp (QuotientGroup.eq.mp hh₀))

/-- Uniqueness of Goursat's quotient isomorphism on `I ≤ G × H`. -/
theorem eq_goursatMulEquiv_of_forall_mem (hI₁ : Function.Surjective (Prod.fst ∘ I.subtype))
    (hI₂ : Function.Surjective (Prod.snd ∘ I.subtype)) :
    have := normal_goursatFst hI₁
    have := normal_goursatSnd hI₂
    ∀ (e : G ⧸ I.goursatFst ≃* H ⧸ I.goursatSnd),
      (∀ g h, (g, h) ∈ I → e (QuotientGroup.mk g) = QuotientGroup.mk h) →
        e = goursatMulEquiv hI₁ hI₂ := by
  dsimp only; have := normal_goursatFst hI₁; have := normal_goursatSnd hI₂
  intro e he; refine MulEquiv.ext fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨⟨⟨g', h⟩, hgh⟩, hg'⟩ := hI₁ g
  dsimp only [Function.comp_apply, coe_subtype] at hg'
  rw [← hg', he g' h hgh, goursatMulEquiv_mk_of_mem hI₁ hI₂ hgh]
end Subgroup

namespace QuotientGroup
section GoursatBijection
variable {G H : Type*} [Group G] [Group H] (M : Subgroup G) [M.Normal] (N : Subgroup H) [N.Normal]
  (e : G ⧸ M ≃* H ⧸ N)

/-- Goursat's fibered-product subgroup `{(g, h) ∈ G × H | e (mk g) = mk h} ≤ G × H`. -/
def goursatSubgroup : Subgroup (G × H) := e.toMonoidHom.graph.comap ((mk' M).prodMap (mk' N))

/-- Definitional unfolding of `QuotientGroup.goursatSubgroup`. -/
theorem goursatSubgroup_def :
    goursatSubgroup M N e = e.toMonoidHom.graph.comap ((mk' M).prodMap (mk' N)) := rfl

/-- Membership criterion for `QuotientGroup.goursatSubgroup M N e`. -/
@[simp, grind =] theorem mem_goursatSubgroup_iff {M : Subgroup G} [M.Normal] {N : Subgroup H}
    [N.Normal] {e : G ⧸ M ≃* H ⧸ N} {p : G × H} :
    p ∈ goursatSubgroup M N e ↔ e (p.1 : G ⧸ M) = (p.2 : H ⧸ N) := Iff.rfl

/-- First coordinate projection from `goursatSubgroup M N e` onto `G` is surjective. -/
theorem surjective_fst_goursatSubgroup :
    Function.Surjective (Prod.fst ∘ (goursatSubgroup M N e).subtype) := fun g ↦ by
  obtain ⟨h, hh⟩ := mk_surjective (e (g : G ⧸ M)); exact ⟨⟨(g, h), hh.symm⟩, rfl⟩

/-- Second coordinate projection from `goursatSubgroup M N e` onto `H` is surjective. -/
theorem surjective_snd_goursatSubgroup :
    Function.Surjective (Prod.snd ∘ (goursatSubgroup M N e).subtype) := fun h ↦ by
  obtain ⟨g, hg⟩ := mk_surjective (e.symm (h : H ⧸ N)); refine ⟨⟨(g, h), ?_⟩, rfl⟩
  rw [mem_goursatSubgroup_iff]; dsimp only; rw [hg, MulEquiv.apply_symm_apply]

/-- The first Goursat kernel of `QuotientGroup.goursatSubgroup M N e` equals `M`. -/
@[simp] theorem goursatFst_goursatSubgroup : (goursatSubgroup M N e).goursatFst = M := by
  ext g; simp [Subgroup.mem_goursatFst, QuotientGroup.eq_one_iff]

/-- The second Goursat kernel of `QuotientGroup.goursatSubgroup M N e` equals `N`. -/
@[simp] theorem goursatSnd_goursatSubgroup : (goursatSubgroup M N e).goursatSnd = N := by
  ext h; rw [Subgroup.mem_goursatSnd, mem_goursatSubgroup_iff]
  dsimp only; rw [mk_one, map_one, eq_comm, QuotientGroup.eq_one_iff]

/-- Transporting `Subgroup.goursatMulEquiv` on `goursatSubgroup M N e` recovers `e`. -/
theorem goursatMulEquiv_goursatSubgroup :
    have := Subgroup.normal_goursatFst (surjective_fst_goursatSubgroup M N e)
    have := Subgroup.normal_goursatSnd (surjective_snd_goursatSubgroup M N e)
    ((quotientMulEquivOfEq (goursatFst_goursatSubgroup M N e).symm).trans
      (Subgroup.goursatMulEquiv (surjective_fst_goursatSubgroup M N e)
        (surjective_snd_goursatSubgroup M N e))).trans
      (quotientMulEquivOfEq (goursatSnd_goursatSubgroup M N e)) = e := by
  have := Subgroup.normal_goursatFst (surjective_fst_goursatSubgroup M N e)
  have := Subgroup.normal_goursatSnd (surjective_snd_goursatSubgroup M N e)
  refine MulEquiv.ext fun q ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective q; obtain ⟨h, hh⟩ := mk_surjective (e (g : G ⧸ M))
  have hmem : (g, h) ∈ goursatSubgroup M N e := hh.symm
  simp only [MulEquiv.trans_apply, quotientMulEquivOfEq_mk,
    Subgroup.goursatMulEquiv_mk_of_mem _ _ hmem, hh]

/-- Fibered-product reconstruction of `I ≤ G × H` from `(goursatFst, goursatSnd, goursatMulEquiv)`.
-/
theorem goursatSubgroup_goursatMulEquiv_eq {I : Subgroup (G × H)}
    (hI₁ : Function.Surjective (Prod.fst ∘ I.subtype))
    (hI₂ : Function.Surjective (Prod.snd ∘ I.subtype)) :
    have := Subgroup.normal_goursatFst hI₁
    have := Subgroup.normal_goursatSnd hI₂
    goursatSubgroup I.goursatFst I.goursatSnd (Subgroup.goursatMulEquiv hI₁ hI₂) = I := by
  have := Subgroup.normal_goursatFst hI₁; have := Subgroup.normal_goursatSnd hI₂
  ext ⟨g, h⟩; exact (Subgroup.mem_iff_goursatMulEquiv_mk_eq hI₁ hI₂).symm

/-- Difference homomorphism `(g, h) ↦ (e (mk g))⁻¹ * mk h` when `G ⧸ M` is mul-commutative. -/
def goursatQuotientHom [IsMulCommutative (G ⧸ M)] : G × H →* H ⧸ N where
  toFun p := (e (p.1 : G ⧸ M))⁻¹ * (p.2 : H ⧸ N)
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have := e.surjective.isMulCommutative
    simp only [Prod.fst_mul, Prod.snd_mul, mk_mul, map_mul, mul_inv_rev]; ac_rfl

/-- Evaluating `QuotientGroup.goursatQuotientHom M N e` on `p : G × H`. -/
@[simp, grind =] theorem goursatQuotientHom_apply [IsMulCommutative (G ⧸ M)] (p : G × H) :
    goursatQuotientHom M N e p = (e (p.1 : G ⧸ M))⁻¹ * (p.2 : H ⧸ N) := rfl

/-- The kernel of `QuotientGroup.goursatQuotientHom M N e` is `goursatSubgroup M N e`. -/
@[simp] theorem ker_goursatQuotientHom [IsMulCommutative (G ⧸ M)] :
    (goursatQuotientHom M N e).ker = goursatSubgroup M N e := by
  ext p; rw [MonoidHom.mem_ker, goursatQuotientHom_apply, inv_mul_eq_one, mem_goursatSubgroup_iff]

/-- When `G ⧸ M` is mul-commutative, `goursatSubgroup M N e` is normal in `G × H`. -/
instance instNormalGoursatSubgroup [IsMulCommutative (G ⧸ M)] :
    (goursatSubgroup M N e).Normal :=
  ker_goursatQuotientHom M N e ▸ (goursatQuotientHom M N e).normal_ker

/-- Normality characterization: `(goursatSubgroup M N e).Normal ↔ IsMulCommutative (G ⧸ M)`. -/
theorem normal_goursatSubgroup_iff :
    (goursatSubgroup M N e).Normal ↔ IsMulCommutative (G ⧸ M) := by
  refine ⟨fun hnorm ↦ .of_comm fun u v ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨x, rfl⟩ := mk_surjective u; obtain ⟨g, rfl⟩ := mk_surjective v
  obtain ⟨h, hh⟩ := mk_surjective (e (g : G ⧸ M))
  have hconj := hnorm.conj_mem (g, h) hh.symm (x, 1)
  have hprod : (x, (1 : H)) * (g, h) * (x, (1 : H))⁻¹ = (x * g * x⁻¹, h) := by ext <;> simp
  rw [hprod, mem_goursatSubgroup_iff] at hconj
  have hquot : ((x * g * x⁻¹ : G) : G ⧸ M) = (g : G ⧸ M) := e.injective (hconj.trans hh)
  rw [mk_mul, mk_mul, mk_inv] at hquot; exact mul_inv_eq_iff_eq_mul.mp hquot

/-- When `G ⧸ M` is mul-commutative, `(G × H) ⧸ goursatSubgroup M N e ≃* H ⧸ N` via
`[(g, h)] ↦ (e [g])⁻¹ * [h]` with inverse `[h] ↦ [(1, h)]`. -/
def quotientGoursatSubgroupMulEquiv [IsMulCommutative (G ⧸ M)] :
    (G × H) ⧸ goursatSubgroup M N e ≃* H ⧸ N :=
  MonoidHom.toMulEquiv
    (lift (goursatSubgroup M N e) (goursatQuotientHom M N e)
      fun _ hp ↦ (ker_goursatQuotientHom M N e).symm ▸ hp)
    (lift N ((mk' (goursatSubgroup M N e)).comp (MonoidHom.inr G H)) fun h hh ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.inr_apply, mk'_apply,
        QuotientGroup.eq_one_iff, mem_goursatSubgroup_iff]
      simp [(QuotientGroup.eq_one_iff h).mpr hh])
    (MonoidHom.ext fun q ↦ by
      have := e.surjective.isMulCommutative
      obtain ⟨⟨g, h⟩, rfl⟩ := mk_surjective q
      obtain ⟨h₀, hh₀⟩ := mk_surjective (e (g : G ⧸ M))
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, lift_mk', goursatQuotientHom_apply, ← hh₀,
        ← mk_inv, ← mk_mul, lift_mk', MonoidHom.comp_apply, MonoidHom.inr_apply, mk'_apply,
        QuotientGroup.eq, mem_goursatSubgroup_iff]
      dsimp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
      rw [inv_one, one_mul, mul_inv_rev, inv_inv, mk_mul, mk_mul, mk_inv, hh₀,
        mul_comm' (h : H ⧸ N)⁻¹, inv_mul_cancel_right])
    (MonoidHom.ext fun q ↦ by obtain ⟨h, rfl⟩ := mk_surjective q; simp)

/-- Evaluating `QuotientGroup.quotientGoursatSubgroupMulEquiv` on a coset of `p : G × H`. -/
@[simp, grind =] theorem quotientGoursatSubgroupMulEquiv_mk [IsMulCommutative (G ⧸ M)]
    (p : G × H) :
    quotientGoursatSubgroupMulEquiv M N e (p : (G × H) ⧸ goursatSubgroup M N e) =
      (e (p.1 : G ⧸ M))⁻¹ * (p.2 : H ⧸ N) := rfl

/-- Evaluating the inverse of `QuotientGroup.quotientGoursatSubgroupMulEquiv` on a coset of `h`. -/
@[simp, grind =] theorem quotientGoursatSubgroupMulEquiv_symm_mk [IsMulCommutative (G ⧸ M)]
    (h : H) :
    (quotientGoursatSubgroupMulEquiv M N e).symm (h : H ⧸ N) =
      (((1, h) : G × H) : (G × H) ⧸ goursatSubgroup M N e) := rfl
end GoursatBijection
end QuotientGroup

/-! ### 3. Subdirect Embeddings, the Monolith, Monolithic Groups, and Birkhoff's Theorem -/

namespace MonoidHom

/-- A group homomorphism `e : G →* ∀ i, Q i` into an indexed product of groups is a *subdirect
embedding* if `e` is injective and every coordinate projection `(Pi.evalMonoidHom Q i).comp e` is
surjective. -/
def IsSubdirectEmbedding {G : Type*} [Group G] {ι : Type*} {Q : ι → Type*} [∀ i, Group (Q i)]
    (e : G →* ∀ i, Q i) : Prop :=
  Function.Injective e ∧ ∀ i, Function.Surjective ((Pi.evalMonoidHom Q i).comp e)

/-- Definitional characterization of `MonoidHom.IsSubdirectEmbedding`. -/
@[simp, grind =] theorem isSubdirectEmbedding_iff {G : Type*} [Group G] {ι : Type*}
    {Q : ι → Type*} [∀ i, Group (Q i)] {e : G →* ∀ i, Q i} :
    e.IsSubdirectEmbedding ↔
      Function.Injective e ∧ ∀ i, Function.Surjective ((Pi.evalMonoidHom Q i).comp e) := Iff.rfl

/-- Non-vacuity witness: the diagonal homomorphism `Multiplicative ℤ →* (Fin 2 → Multiplicative ℤ)`
is a subdirect embedding. -/
theorem isSubdirectEmbedding_pi_id_multiplicative_int :
    (MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.id (Multiplicative ℤ)).IsSubdirectEmbedding :=
  ⟨fun _ _ h ↦ by simpa using congrFun h 0, fun _ g ↦ ⟨g, rfl⟩⟩

/-- Non-tautology witness: repeating `MonoidHom.fst` on `Multiplicative ℤ × Multiplicative ℤ` over
`Fin 2` is coordinate-surjective yet fails `IsSubdirectEmbedding`. -/
theorem not_isSubdirectEmbedding_pi_fst_multiplicative_int :
    ¬ (MonoidHom.pi fun _ : Fin 2 ↦
        MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).IsSubdirectEmbedding := by
  rw [isSubdirectEmbedding_iff]; rintro ⟨hinj, -⟩
  have heq : (MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (1, Multiplicative.ofAdd 1) =
      (MonoidHom.pi fun _ : Fin 2 ↦ MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)) (1, 1) :=
    rfl
  exact one_ne_zero (congrArg (Multiplicative.toAdd ∘ Prod.snd) (hinj heq))
end MonoidHom

namespace QuotientGroup

/-- The product homomorphism `QuotientGroup.piMk' N` is a subdirect embedding if and only if
`(⨅ i, N i) = ⊥`. -/
@[grind =] theorem isSubdirectEmbedding_piMk'_iff {G : Type*} [Group G] {ι : Type*}
    (N : ι → Subgroup G) [∀ i, (N i).Normal] :
    (piMk' N).IsSubdirectEmbedding ↔ (⨅ i, N i) = ⊥ := by
  rw [MonoidHom.isSubdirectEmbedding_iff, ← MonoidHom.ker_eq_bot_iff, ker_piMk']
  exact and_iff_left fun i ↦ mk'_surjective (N i)
end QuotientGroup

namespace Group
section MonolithAndIsMonolithic
variable {G : Type*} [Group G]
variable (G) in
/-- The *monolith* of a group `G` is the intersection of all nontrivial normal subgroups of `G`. -/
def monolith : Subgroup G := ⨅ (N : Subgroup G) (_ : N.Normal) (_ : N ≠ ⊥), N

variable (G) in
/-- Definitional unfolding of `Group.monolith`. -/
theorem monolith_def : monolith G = ⨅ (N : Subgroup G) (_ : N.Normal) (_ : N ≠ ⊥), N := rfl

/-- Membership criterion for `Group.monolith G`. -/
theorem mem_monolith_iff {g : G} :
    g ∈ monolith G ↔ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → g ∈ N := by
  simp [monolith_def, Subgroup.mem_iInf]

/-- Order characterization of subgroups contained in `Group.monolith G`. -/
theorem le_monolith_iff {H : Subgroup G} :
    H ≤ monolith G ↔ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → H ≤ N := by simp [monolith_def]

/-- `Group.monolith G` is contained in every nontrivial normal subgroup `N` of `G`. -/
theorem monolith_le_of_normal_ne_bot {N : Subgroup G} [hN : N.Normal] (hne : N ≠ ⊥) :
    monolith G ≤ N := le_monolith_iff.mp le_rfl N hN hne

private lemma map_monolith_mulEquiv_le {H : Type*} [Group H] (e : G ≃* H) :
    (monolith G).map e.toMonoidHom ≤ monolith H := by
  rw [le_monolith_iff]; intro M hM hne; rw [Subgroup.map_le_iff_le_comap]
  have hnorm : (M.comap e.toMonoidHom).Normal := hM.comap e.toMonoidHom
  have hne' : M.comap e.toMonoidHom ≠ ⊥ := fun hbot ↦ hne <| eq_bot_iff.mpr fun y hy ↦ by
    have hy' : e.symm y ∈ M.comap e.toMonoidHom := by simpa using hy
    rw [hbot, Subgroup.mem_bot] at hy'; exact (map_eq_one_iff e.symm e.symm.injective).mp hy'
  exact monolith_le_of_normal_ne_bot hne'

/-- Group isomorphisms map `Group.monolith G` onto `Group.monolith H`. -/
@[simp] theorem map_monolith_mulEquiv {H : Type*} [Group H] (e : G ≃* H) :
    (monolith G).map (e : G →* H) = monolith H := by
  refine le_antisymm (map_monolith_mulEquiv_le e) ?_
  calc monolith H = ((monolith H).map (e.symm : H →* G)).map (e : G →* H) := by
        rw [Subgroup.map_map]
        ext y; simp
    _ ≤ (monolith G).map (e : G →* H) := Subgroup.map_mono (map_monolith_mulEquiv_le e.symm)

variable (G) in
/-- The monolith `Group.monolith G` is a characteristic subgroup of `G`. -/
instance instCharacteristicMonolith : (monolith G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ map_monolith_mulEquiv ϕ

variable (G) in
/-- A group `G` is *monolithic* (or *subdirectly irreducible*) if `Group.monolith G ≠ ⊥`. -/
class IsMonolithic : Prop where
  /-- The intersection of all nontrivial normal subgroups of `G` is nontrivial. -/
  monolith_ne_bot : monolith G ≠ ⊥

variable (G) in
/-- Definitional characterization of `Group.IsMonolithic`. -/
theorem isMonolithic_iff : IsMonolithic G ↔ monolith G ≠ ⊥ :=
  ⟨fun h ↦ h.monolith_ne_bot, fun h ↦ ⟨h⟩⟩

/-- Every monolithic group is nontrivial. -/
theorem IsMonolithic.nontrivial (h : IsMonolithic G) : Nontrivial G := by
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  exact h.monolith_ne_bot (Subsingleton.elim (monolith G) ⊥)

namespace IsMonolithic

/-- Every monolithic group carries a `Nontrivial` instance. -/
instance (priority := 100) instNontrivial [h : IsMonolithic G] : Nontrivial G :=
  h.nontrivial

end IsMonolithic

/-- Isomorphism invariance of `Group.IsMonolithic`. -/
theorem isMonolithic_congr {H : Type*} [Group H] (e : G ≃* H) :
    IsMonolithic G ↔ IsMonolithic H := by
  rw [isMonolithic_iff, isMonolithic_iff, ← map_monolith_mulEquiv e]
  refine not_congr ⟨fun hbot ↦ by rw [hbot, Subgroup.map_bot],
    fun hbot ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hex : e x ∈ (monolith G).map (e : G →* H) := Subgroup.mem_map_of_mem (e : G →* H) hx
  rw [hbot, Subgroup.mem_bot] at hex; exact (map_eq_one_iff e e.injective).mp hex

/-- In a monolithic group `G`, any normal family with `(⨅ i, N i) = ⊥` contains some `N i = ⊥`. -/
theorem IsMonolithic.exists_eq_bot_of_iInf_eq_bot [hG : IsMonolithic G] {ι : Type*}
    (N : ι → Subgroup G) [∀ i, (N i).Normal] (hN : (⨅ i, N i) = ⊥) : ∃ i, N i = ⊥ := by
  by_contra! hne
  have hle : monolith G ≤ ⨅ i, N i := le_iInf fun i ↦ monolith_le_of_normal_ne_bot (hne i)
  exact hG.monolith_ne_bot (le_bot_iff.mp (hN ▸ hle))

/-- For any subdirect embedding `e : G →* ∀ i, Q i` of a monolithic group `G`, some coordinate
projection `(Pi.evalMonoidHom Q i).comp e` is injective. -/
theorem IsMonolithic.exists_injective_eval_of_isSubdirectEmbedding [hG : IsMonolithic G]
    {ι : Type*} {Q : ι → Type*} [∀ i, Group (Q i)] {e : G →* ∀ i, Q i}
    (he : e.IsSubdirectEmbedding) :
    ∃ i, Function.Injective ((Pi.evalMonoidHom Q i).comp e) := by
  let N : ι → Subgroup G := fun i ↦ ((Pi.evalMonoidHom Q i).comp e).ker
  have hiInf : (⨅ i, N i) = ⊥ := by
    have hker : (⨅ i, N i) = e.ker := by ext g; simp [N, Subgroup.mem_iInf, funext_iff]
    rw [hker, MonoidHom.ker_eq_bot_iff]; exact he.1
  obtain ⟨i, hi⟩ := hG.exists_eq_bot_of_iInf_eq_bot N hiInf
  exact ⟨i, (MonoidHom.ker_eq_bot_iff _).mp hi⟩
end MonolithAndIsMonolithic
section MonolithUniverseEquivalences
variable {G : Type u} [Group G]

/-- Equivalence between `Group.IsMonolithic G` and nontriviality together with irreducibility of
`⊥` under indexed intersections of normal subgroups. -/
theorem isMonolithic_iff_nontrivial_and_forall_iInf_eq_bot :
    IsMonolithic G ↔
      Nontrivial G ∧ ∀ (ι : Type u) (N : ι → Subgroup G) [∀ i, (N i).Normal],
        (⨅ i, N i) = ⊥ → ∃ i, N i = ⊥ := by
  refine ⟨fun hG ↦ ⟨hG.nontrivial, fun ι N _ hN ↦ hG.exists_eq_bot_of_iInf_eq_bot N hN⟩,
    fun h ↦ ⟨fun hmon ↦ ?_⟩⟩
  let ι : Type u := {N : Subgroup G // N.Normal ∧ N ≠ ⊥}
  let f : ι → Subgroup G := Subtype.val
  have hf_norm : ∀ i : ι, (f i).Normal := fun i ↦ i.property.1
  have hiInf : (⨅ i : ι, f i) = ⊥ := by
    rw [← hmon]; ext g; simp [f, ι, mem_monolith_iff, Subgroup.mem_iInf]
  obtain ⟨i, hi⟩ := @h.2 ι f hf_norm hiInf; exact i.property.2 hi

/-- Birkhoff characterization of monolithic groups via subdirect embeddings in `Type u`. -/
theorem isMonolithic_iff_nontrivial_and_forall_isSubdirectEmbedding :
    IsMonolithic G ↔
      Nontrivial G ∧ ∀ {ι : Type u} {Q : ι → Type u} [∀ i, Group (Q i)] (e : G →* ∀ i, Q i),
        e.IsSubdirectEmbedding → ∃ i, Function.Injective ((Pi.evalMonoidHom Q i).comp e) := by
  refine ⟨fun hG ↦ ⟨hG.nontrivial, fun e he ↦ hG.exists_injective_eval_of_isSubdirectEmbedding he⟩,
    fun h ↦ ⟨fun hmon ↦ ?_⟩⟩
  let ι : Type u := {N : Subgroup G // N.Normal ∧ N ≠ ⊥}
  let f : ι → Subgroup G := Subtype.val
  have hf_norm : ∀ i : ι, (f i).Normal := fun i ↦ i.property.1
  have hiInf : (⨅ i : ι, f i) = ⊥ := by
    rw [← hmon]; ext g; simp [f, ι, mem_monolith_iff, Subgroup.mem_iInf]
  have hsub : (@QuotientGroup.piMk' G _ ι f hf_norm).IsSubdirectEmbedding :=
    (@QuotientGroup.isSubdirectEmbedding_piMk'_iff G _ ι f hf_norm).mpr hiInf
  obtain ⟨i, hinj⟩ := h.2 (@QuotientGroup.piMk' G _ ι f hf_norm) hsub
  have hker : (QuotientGroup.mk' (f i)).ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr hinj
  rw [QuotientGroup.ker_mk'] at hker; exact i.property.2 hker
end MonolithUniverseEquivalences
end Group

namespace QuotientGroup

/-- Preimage of `Group.monolith (G ⧸ N)` under `mk' N` equals `⨅ (M) (_ : M.Normal) (_ : N < M), M`.
-/
@[simp] theorem comap_mk'_monolith {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (Group.monolith (G ⧸ N)).comap (mk' N) = ⨅ (M : Subgroup G) (_ : M.Normal) (_ : N < M), M := by
  ext g; simp only [Subgroup.mem_comap, mk'_apply, Group.mem_monolith_iff, Subgroup.mem_iInf]
  constructor
  · intro h M hM hNM
    let Q : Subgroup (G ⧸ N) := M.map (mk' N)
    have hQ_norm : Q.Normal := hM.map (mk' N) (mk'_surjective N)
    have hQ_ne : Q ≠ ⊥ := fun hbot ↦ hNM.ne <| by
      have hcomap : Q.comap (mk' N) = N := by rw [hbot, MonoidHom.comap_bot, ker_mk']
      rwa [Subgroup.comap_map_eq, ker_mk', sup_eq_left.mpr hNM.le, eq_comm] at hcomap
    have hgMN : g ∈ Q.comap (mk' N) := h Q hQ_norm hQ_ne
    rwa [Subgroup.comap_map_eq, ker_mk', sup_eq_left.mpr hNM.le] at hgMN
  · intro h Q hQ hQ_ne
    have hM_norm : (Q.comap (mk' N)).Normal := hQ.comap (mk' N)
    have hNM_lt : N < Q.comap (mk' N) := lt_of_le_of_ne (le_comap_mk' N Q) fun heq ↦ hQ_ne <| by
      rw [← Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N) Q, ← heq, map_mk'_self]
    exact h (Q.comap (mk' N)) hM_norm hNM_lt

/-- Quotient monolithic criterion: `G ⧸ N` is monolithic iff `N ≠ ⊤` and `N` is strictly below the
intersection of all normal subgroups of `G` strictly containing `N`. -/
theorem isMonolithic_iff {G : Type*} [Group G] {N : Subgroup G} [N.Normal] :
    Group.IsMonolithic (G ⧸ N) ↔ N ≠ ⊤ ∧ N < ⨅ (M : Subgroup G) (_ : M.Normal) (_ : N < M), M := by
  rw [Group.isMonolithic_iff, ← comap_mk'_monolith N]
  constructor
  · intro hne
    have hNtop : N ≠ ⊤ := by
      rintro rfl; have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := subsingleton_quotient_top
      exact hne (Subsingleton.elim _ _)
    refine ⟨hNtop, lt_of_le_of_ne (le_comap_mk' N _) fun heq ↦ hne ?_⟩
    exact Subgroup.comap_injective (mk'_surjective N)
      (by rw [← heq, MonoidHom.comap_bot, ker_mk'])
  · rintro ⟨-, hlt⟩ hbot; rw [hbot, MonoidHom.comap_bot, ker_mk'] at hlt; exact lt_irrefl N hlt
end QuotientGroup

namespace Group
section BirkhoffSubdirectRepresentation
variable {G : Type*} [Group G]
/-- For every normal subgroup `M` maximal with respect to `K ≤ M` and `g ∉ M`, the coset
`(g : G ⧸ M)` lies in `Group.monolith (G ⧸ M)` and is nontrivial. -/
theorem mem_monolith_quotient_of_maximal_normal_notMem {K M : Subgroup G} {g : G}
    (hM : Maximal (fun L : Subgroup G ↦ L.Normal ∧ K ≤ L ∧ g ∉ L) M) :
    have := hM.prop.1
    (g : G ⧸ M) ∈ monolith (G ⧸ M) ∧ (g : G ⧸ M) ≠ 1 := by
  have := hM.prop.1
  refine ⟨?_, mt (QuotientGroup.eq_one_iff g).mp hM.prop.2.2⟩
  change g ∈ (monolith (G ⧸ M)).comap (QuotientGroup.mk' M)
  rw [QuotientGroup.comap_mk'_monolith]; simp only [Subgroup.mem_iInf]
  intro L hL hML; by_contra hgL
  exact hML.not_ge (hM.le_of_ge ⟨hL, hM.prop.2.1.trans hML.le, hgL⟩ hML.le)

/-- For every normal subgroup `M` maximal with respect to `K ≤ M` and `g ∉ M`, the quotient
`G ⧸ M` is monolithic. -/
theorem isMonolithic_quotient_of_maximal_normal_notMem {K M : Subgroup G} {g : G}
    (hM : Maximal (fun L : Subgroup G ↦ L.Normal ∧ K ≤ L ∧ g ∉ L) M) :
    have := hM.prop.1
    IsMonolithic (G ⧸ M) := by
  have := hM.prop.1
  obtain ⟨hmem, hne⟩ := mem_monolith_quotient_of_maximal_normal_notMem hM
  exact ⟨fun hbot ↦ hne (Subgroup.mem_bot.mp (hbot ▸ hmem))⟩

/-- Zorn normal separation: given `K ⊴ G` and `g ∉ K`, there exists `M ⊴ G` maximal with respect
to `K ≤ M` and `g ∉ M`, with `G ⧸ M` monolithic and `(g : G ⧸ M) ∈ Group.monolith (G ⧸ M)`. -/
theorem exists_maximal_normal_notMem {K : Subgroup G} [hK : K.Normal] {g : G} (hg : g ∉ K) :
    ∃ (M : Subgroup G) (_ : M.Normal),
      Maximal (fun L : Subgroup G ↦ L.Normal ∧ K ≤ L ∧ g ∉ L) M ∧
        K ≤ M ∧ g ∉ M ∧ IsMonolithic (G ⧸ M) ∧
        (g : G ⧸ M) ∈ monolith (G ⧸ M) ∧ (g : G ⧸ M) ≠ 1 := by
  let S : Set (Subgroup G) := {L : Subgroup G | L.Normal ∧ K ≤ L ∧ g ∉ L}
  obtain ⟨M, hKM, hmax⟩ := zorn_le_nonempty₀ S (fun c hc hchain L₀ hL₀ ↦ by
    refine ⟨sSup c, ⟨Subgroup.sSup_normal c fun L hL ↦ (hc hL).1,
      (hc hL₀).2.1.trans (le_sSup hL₀), fun hg_sup ↦ ?_⟩, fun L hL ↦ le_sSup hL⟩
    obtain ⟨L, hLc, hgL⟩ :=
      (Subgroup.mem_sSup_of_directedOn ⟨L₀, hL₀⟩ hchain.directedOn).mp hg_sup
    exact (hc hLc).2.2 hgL) K ⟨hK, le_rfl, hg⟩
  have hM_norm : M.Normal := hmax.prop.1
  obtain ⟨hmem, hne⟩ := mem_monolith_quotient_of_maximal_normal_notMem hmax
  exact ⟨M, hM_norm, hmax, hKM, hmax.prop.2.2,
    isMonolithic_quotient_of_maximal_normal_notMem hmax, hmem, hne⟩

variable (G) in
/-- Index type of normal subgroups `M ⊴ G` whose quotient `G ⧸ M` is monolithic. -/
def MonolithicQuotientIndex : Type _ :=
  {M : Subgroup G // ∃ (_ : M.Normal), IsMonolithic (G ⧸ M)}

/-- Every `M : Group.MonolithicQuotientIndex G` is normal in `G`. -/
instance instNormalValMonolithicQuotientIndex (M : MonolithicQuotientIndex G) : M.val.Normal :=
  M.property.choose

/-- Every quotient `G ⧸ M.1` (`M : Group.MonolithicQuotientIndex G`) is monolithic. -/
instance instIsMonolithicQuotientMonolithicQuotientIndex (M : MonolithicQuotientIndex G) :
    IsMonolithic (G ⧸ M.val) := M.property.choose_spec

variable (G) in
/-- Intersection of all normal subgroups `M` of `G` with monolithic quotient `G ⧸ M` equals `⊥`. -/
@[simp] theorem iInf_monolithicQuotientIndex :
    (⨅ M : MonolithicQuotientIndex G, M.val) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_; by_contra hg1
  have hg_not_bot : g ∉ (⊥ : Subgroup G) := by rwa [Subgroup.mem_bot]
  obtain ⟨M, hM_norm, -, -, hgM, hM_mono, -, -⟩ := exists_maximal_normal_notMem hg_not_bot
  exact hgM (Subgroup.mem_iInf.mp hg ⟨M, hM_norm, hM_mono⟩)

variable (G) in
/-- Canonical Birkhoff homomorphism `G →* ∀ M : MonolithicQuotientIndex G, G ⧸ M.1`. -/
def birkhoffSubdirectHom : G →* ∀ M : MonolithicQuotientIndex G, G ⧸ M.val :=
  QuotientGroup.piMk' fun M : MonolithicQuotientIndex G ↦ M.val

variable (G) in
/-- Definitional unfolding of `Group.birkhoffSubdirectHom`. -/
theorem birkhoffSubdirectHom_def :
    birkhoffSubdirectHom G = QuotientGroup.piMk' (fun M : MonolithicQuotientIndex G ↦ M.val) := rfl

variable (G) in
/-- Evaluating `Group.birkhoffSubdirectHom G` at `g` and index `M` gives `(g : G ⧸ M.1)`. -/
@[simp, grind =] theorem birkhoffSubdirectHom_apply (g : G) (M : MonolithicQuotientIndex G) :
    birkhoffSubdirectHom G g M = (g : G ⧸ M.val) := rfl

variable (G) in
/-- Birkhoff's subdirect representation theorem: `Group.birkhoffSubdirectHom G` is a subdirect
embedding of `G` into the product of its monolithic quotients. -/
theorem isSubdirectEmbedding_birkhoffSubdirectHom :
    (birkhoffSubdirectHom G).IsSubdirectEmbedding := by
  rw [birkhoffSubdirectHom_def, QuotientGroup.isSubdirectEmbedding_piMk'_iff]
  exact iInf_monolithicQuotientIndex G
end BirkhoffSubdirectRepresentation
section ConcreteWitnesses

/-- The cyclic group `Multiplicative (ZMod 4)` of order `4` is monolithic. -/
theorem isMonolithic_multiplicative_zmod_four : IsMonolithic (Multiplicative (ZMod 4)) := by
  refine ⟨fun hbot ↦ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) ?_⟩
  rw [← Subgroup.mem_bot, ← hbot, mem_monolith_iff]; intro N _ hne
  obtain ⟨x, hxN, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hne
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x; fin_cases a
  · exact absurd rfl hx1
  · exact (by decide : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 2) ▸ N.mul_mem hxN hxN
  · exact hxN
  · exact (by decide : Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd 3 =
      Multiplicative.ofAdd 2) ▸ N.mul_mem hxN hxN

/-- The quaternion group `QuaternionGroup 2` ($Q_8$) is monolithic. -/
theorem isMonolithic_quaternionGroup_two : IsMonolithic (QuaternionGroup 2) := by
  refine ⟨fun hbot ↦ (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1) ?_⟩
  rw [← Subgroup.mem_bot, ← hbot, mem_monolith_iff]; intro N _ hne
  obtain ⟨x, hxN, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hne
  rcases x with i | i
  · fin_cases i
    · exact absurd rfl hx1
    · exact (by decide : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.a 1 =
        QuaternionGroup.a 2) ▸ N.mul_mem hxN hxN
    · exact hxN
    · exact (by decide : (QuaternionGroup.a 3 : QuaternionGroup 2) * QuaternionGroup.a 3 =
        QuaternionGroup.a 2) ▸ N.mul_mem hxN hxN
  · have hsq : (QuaternionGroup.xa i : QuaternionGroup 2) * QuaternionGroup.xa i =
        QuaternionGroup.a 2 := by simp
    exact hsq ▸ N.mul_mem hxN hxN

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is not monolithic. -/
theorem not_isMonolithic_multiplicative_zmod_two_prod :
    ¬ IsMonolithic (Multiplicative (ZMod 2 × ZMod 2)) := by
  rw [isMonolithic_iff, not_not, ← le_bot_iff, ← QuotientGroup.kleinFourSubgroups_one_inf_two]
  refine le_inf (monolith_le_of_normal_ne_bot fun hbot ↦ ?_)
    (monolith_le_of_normal_ne_bot fun hbot ↦ ?_)
  · have hmem : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∈
        QuotientGroup.kleinFourSubgroups 1 := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ≠ 1) hmem
  · have hmem : Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2) ∈
        QuotientGroup.kleinFourSubgroups 2 := QuotientGroup.mem_kleinFourSubgroups_two.mpr rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2) ≠ 1) hmem

/-- The infinite cyclic group `Multiplicative ℤ` is not monolithic. -/
theorem not_isMonolithic_multiplicative_int : ¬ IsMonolithic (Multiplicative ℤ) := by
  rw [isMonolithic_iff, not_not]; refine eq_bot_iff.mpr fun g hg ↦ ?_
  rw [Subgroup.mem_bot]; by_contra hg1
  let k : ℤ := Multiplicative.toAdd g
  have hk0 : k ≠ 0 := fun hk ↦ hg1 (Multiplicative.toAdd.injective hk)
  let m : ℤ := (k.natAbs : ℤ) + 1
  let N : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd m)
  have hN_ne : N ≠ ⊥ := fun hbot ↦ by
    have hmem : Multiplicative.ofAdd m ∈ N := Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at hmem; have hm0 : m = 0 := congrArg Multiplicative.toAdd hmem
    omega
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp (monolith_le_of_normal_ne_bot hN_ne hg)
  have hmul : q * m = k := by simpa [k, mul_comm] using congrArg Multiplicative.toAdd hq
  have hdvd : k.natAbs + 1 ∣ k.natAbs := by
    have hdvd_nat := Int.natAbs_dvd_natAbs.mpr (⟨q, by rw [mul_comm, hmul]⟩ : m ∣ k)
    have hm_abs : m.natAbs = k.natAbs + 1 := by omega
    rwa [hm_abs] at hdvd_nat
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hdvd) (by omega)
end ConcreteWitnesses
end Group
