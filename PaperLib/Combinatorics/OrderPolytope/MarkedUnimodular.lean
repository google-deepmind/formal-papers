module

public import PaperLib.Combinatorics.OrderPolytope.MarkedFacets

import PaperLib.Combinatorics.OrderPolytope.Facets
import Mathlib.Tactic.Linarith

/-!
# Non-Star Affine and Unimodular Equivalence of Marked Chain-Order Polytopes

Single-element coordinate-shear affine equivalences and unimodular equivalences between marked
chain-order polytopes $\mathcal{CO}_{U_1 \cup \{q\}, U_2 \setminus \{q\}}(\lambda)$ and
$\mathcal{CO}_{U_1, U_2}(\lambda)$ across any maximal unmarked element $q \in U_2$ that is not a
marked star element, together with positive and negative unimodular-equivalence witnesses.

## Main declarations

- `Order.exists_affineEquiv_markedChainOrderPolytope_of_not_isMarkedStarElement`: when $q$ is
  maximal in $U_2$ and is not a marked star element, moving $q$ from $U_2$ to $U_1$ preserves
  the marked chain-order polytope up to an integer-linear affine equivalence with integer
  translation on integer markings.
- `Order.unimodularlyEquivalent_markedChainOrderPolytope_of_not_isMarkedStarElement`: unimodular
  equivalence across a maximal non-star element $q \in U_2$ when $\lambda$ takes integer values.
- `Order.unimodularlyEquivalent_markedChainOrderPolytope_fin_five`: concrete unimodular
  equivalence between the marked order polytope and a mixed marked chain-order polytope on the
  interior-marked five-element chain.
- `Order.not_unimodularlyEquivalent_markedOrderPolytope_markedChainPolytope_withBotTop_posetX`:
  negative witness showing that the marked order polytope and marked chain polytope of the
  bounded extension of `Order.PosetX` are not unimodularly equivalent.

## References

* Ghislain Fourier, *On facet gaps of order and chain polytopes*, arXiv:2608.19989 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Private coordinate-shear and finite supremum helpers -/

private noncomputable def markedExtendLinear {P : Type*} (A : Set P) (r : P) :
    ({p : P // p ∉ A} → ℝ) →ₗ[ℝ] ℝ :=
  @dite _ (r ∈ A) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hr ↦ LinearMap.proj (R := ℝ) ⟨r, hr⟩)

private noncomputable def markedExtendConst {P : Type*} (A : Set P) (lam : A → ℝ) (r : P) : ℝ :=
  @dite ℝ (r ∈ A) (Classical.propDecidable _) (fun hr ↦ lam ⟨r, hr⟩) (fun _ ↦ 0)

private lemma markedExtend_eq_linear_add_const {P : Type*} (A : Set P) (lam : A → ℝ)
    (x : {p : P // p ∉ A} → ℝ) (r : P) :
    markedExtend A lam x r = markedExtendLinear A r x + markedExtendConst A lam r := by
  by_cases hr : r ∈ A <;> simp [markedExtendLinear, markedExtendConst, hr]

private lemma lower_markedExtend_nonempty {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (hmark : IsMarkedPoset P A lam) (v : {p : P // p ∉ A} → ℝ)
    (u : {p : P // p ∉ A}) : (markedExtend A lam v '' {s : P | s < u.val}).Nonempty := by
  obtain ⟨a, ha⟩ :=
    (Finite.to_wellFoundedLT (α := P)).exists_minimal (Set.Iic u.val) ⟨u.val, le_rfl⟩
  have haA : a ∈ A :=
    (isMarkedPoset_iff.mp hmark).1 a fun z hza ↦ ha.le_of_le (hza.trans ha.prop) hza
  exact ⟨markedExtend A lam v a, a, lt_of_le_of_ne ha.prop fun h ↦ u.property (h ▸ haA), rfl⟩

private lemma csSup_mem_of_finite_real {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hm : hfin.toFinset.max' hne' ∈ s := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  exact (le_antisymm (csSup_le hne fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
    (le_csSup hfin.bddAbove hm)) ▸ hm

private noncomputable def coordShearAffineEquiv {ι : Type*} [DecidableEq ι] (q : ι)
    (sgn : ℝ) (sgnZ : ℤ) (hsgn : sgn * sgn = 1) (hsgnZ : sgnZ * sgnZ = 1)
    (hsgn_eq : (sgnZ : ℝ) = sgn) (c : ℝ) (Lℝ : (ι → ℝ) →ₗ[ℝ] ℝ) (Lℤ : (ι → ℤ) →+ ℤ)
    (hLℝ_indep : ∀ (y : ι → ℝ) (a : ℝ), Lℝ (fun u ↦ if u = q then a else y u) = Lℝ y)
    (hLℤ_indep : ∀ (z : ι → ℤ) (a : ℤ), Lℤ (fun u ↦ if u = q then a else z u) = Lℤ z)
    (hcompat : ∀ z : ι → ℤ, Lℝ (fun i ↦ (z i : ℝ)) = (Lℤ z : ℝ)) :
    { p : ((ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)) × ((ι → ℤ) ≃+ (ι → ℤ)) //
      (∀ z : ι → ℤ, p.1.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (p.2 z j : ℝ)) ∧
      ∀ (x : ι → ℝ) (u : ι), p.1 x u = if u = q then c + sgn * x q + Lℝ x else x u } := by
  let fℝ (d : ℝ) (y : ι → ℝ) (u : ι) : ℝ := if u = q then d + sgn * y q + Lℝ y else y u
  let gℝ (d : ℝ) (y : ι → ℝ) (u : ι) : ℝ :=
    if u = q then -sgn * d + sgn * y q - sgn * Lℝ y else y u
  let fℤ (z : ι → ℤ) (u : ι) : ℤ := if u = q then sgnZ * z q + Lℤ z else z u
  let gℤ (z : ι → ℤ) (u : ι) : ℤ := if u = q then sgnZ * z q - sgnZ * Lℤ z else z u
  have hgfℝ (d : ℝ) (y : ι → ℝ) : gℝ d (fℝ d y) = y := funext fun u ↦ by
    dsimp only [fℝ, gℝ]; rw [hLℝ_indep y (d + sgn * y q + Lℝ y)]
    by_cases huq : u = q
    · subst huq; simp only [↓reduceIte]
      calc -sgn * d + sgn * (d + sgn * y u + Lℝ y) - sgn * Lℝ y
          = (sgn * sgn) * y u := by ring
        _ = y u := by rw [hsgn, one_mul]
    · simp [huq]
  have hfgℝ (d : ℝ) (y : ι → ℝ) : fℝ d (gℝ d y) = y := funext fun u ↦ by
    dsimp only [fℝ, gℝ]; rw [hLℝ_indep y (-sgn * d + sgn * y q - sgn * Lℝ y)]
    by_cases huq : u = q
    · subst huq; simp only [↓reduceIte]
      calc d + sgn * (-sgn * d + sgn * y u - sgn * Lℝ y) + Lℝ y
          = d * (1 - sgn * sgn) + (sgn * sgn) * y u + Lℝ y * (1 - sgn * sgn) := by ring
        _ = y u := by rw [hsgn]; ring
    · simp [huq]
  have hgfℤ (z : ι → ℤ) : gℤ (fℤ z) = z := funext fun u ↦ by
    dsimp only [fℤ, gℤ]; rw [hLℤ_indep z (sgnZ * z q + Lℤ z)]
    by_cases huq : u = q
    · subst huq; simp only [↓reduceIte]
      calc sgnZ * (sgnZ * z u + Lℤ z) - sgnZ * Lℤ z = (sgnZ * sgnZ) * z u := by ring
        _ = z u := by rw [hsgnZ, one_mul]
    · simp [huq]
  have hfgℤ (z : ι → ℤ) : fℤ (gℤ z) = z := funext fun u ↦ by
    dsimp only [fℤ, gℤ]; rw [hLℤ_indep z (sgnZ * z q - sgnZ * Lℤ z)]
    by_cases huq : u = q
    · subst huq; simp only [↓reduceIte]
      calc sgnZ * (sgnZ * z u - sgnZ * Lℤ z) + Lℤ z
          = (sgnZ * sgnZ) * z u + Lℤ z * (1 - sgnZ * sgnZ) := by ring
        _ = z u := by rw [hsgnZ]; ring
    · simp [huq]
  let e : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) :=
    { toFun := fℝ c, invFun := gℝ c, left_inv := hgfℝ c, right_inv := hfgℝ c
      linear :=
        { toFun := fℝ 0, invFun := gℝ 0, left_inv := hgfℝ 0, right_inv := hfgℝ 0
          map_add' := fun x y ↦ funext fun u ↦ by
            dsimp only [fℝ]; by_cases huq : u = q
            · simp [huq, map_add]; ring
            · simp [huq]
          map_smul' := fun r x ↦ funext fun u ↦ by
            dsimp only [fℝ]; by_cases huq : u = q
            · simp [huq, map_smul]; ring
            · simp [huq] }
      map_vadd' := fun p v ↦ funext fun u ↦ by
        dsimp only [fℝ]; by_cases huq : u = q
        · simp [vadd_eq_add, huq, map_add]; ring
        · simp [huq] }
  let L : (ι → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fℤ, invFun := gℤ, left_inv := hgfℤ, right_inv := hfgℤ
      map_add' := fun x y ↦ funext fun u ↦ by
        dsimp only [fℤ]; by_cases huq : u = q
        · simp [huq, map_add]; ring
        · simp [huq] }
  refine ⟨(e, L), fun z ↦ funext fun u ↦ ?_, fun x u ↦ rfl⟩
  dsimp only [e, L, AffineEquiv.coe_linear, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, fℝ, fℤ]
  by_cases huq : u = q <;> simp [huq, hcompat z, hsgn_eq]

/-! ### Non-star affine and unimodular equivalence -/

section NonStarEquivalence

private lemma unique_satChain_sum_eq {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    {a₀ : A} {C₀ : Finset {p : P // p ∉ A}} (hC₀ : IsMarkedSatChain P A q a₀ C₀)
    (huniq : ∀ a C, IsMarkedSatChain P A q a C → (a, C) = (a₀, C₀))
    {v : {p : P // p ∉ A} → ℝ} (hv : v ∈ markedOrderPolytope P A lam) :
    lam a₀ + ∑ w ∈ C₀, markedTransfer A lam U₂ v w = markedExtend A lam v q.val := by
  classical
  have hle := markedTransfer_sum_markedSatChain_le hmark hadm hq hC₀ v
  obtain ⟨s₀, hs₀, hs₀Eq⟩ := csSup_mem_of_finite_real
    ((Set.toFinite {s : P | s < q.val}).image (markedExtend A lam v))
    (lower_markedExtend_nonempty hmark v q)
  obtain ⟨s, hs⟩ := (Finite.to_wellFoundedGT (α := P)).exists_maximal
    {s' : P | s₀ ≤ s' ∧ s' < q.val} ⟨s₀, le_rfl, hs₀⟩
  have hsq : s ⋖ q.val := ⟨hs.prop.2, fun w hsw hwq ↦
    hsw.not_ge (hs.le_of_ge ⟨hs.prop.1.trans hsw.le, hwq⟩ hsw.le)⟩
  have hge : markedExtend A lam v q.val ≤ lam a₀ + ∑ w ∈ C₀, markedTransfer A lam U₂ v w := by
    rw [← Finset.add_sum_erase C₀ _ hC₀.mem_self, markedTransfer_of_mem_u₂ hq,
      markedExtend_of_notMem q.property, ← hs₀Eq]
    have hv_s₀s : markedExtend A lam v s₀ ≤ markedExtend A lam v s :=
      mem_markedOrderPolytope.mp hv hs.prop.1
    by_cases hsA : s ∈ A
    · obtain ⟨ha_eq, hC_eq⟩ := Prod.mk.inj
        (huniq ⟨s, hsA⟩ {q} (isMarkedSatChain_singleton_iff.mpr hsq))
      subst ha_eq hC_eq
      rw [Finset.erase_singleton, Finset.sum_empty,
        ← markedExtend_of_mem (lam := lam) (x := v) hsA]
      linarith
    · let s' : {p : P // p ∉ A} := ⟨s, hsA⟩
      obtain ⟨a', C', hC'⟩ := exists_isMarkedSatChain_of_isMarkedPoset hmark s'
      obtain ⟨ha_eq, hC_eq⟩ := Prod.mk.inj
        (huniq a' (insert q C') (isMarkedSatChain_insert_of_covBy hsq hC'))
      subst ha_eq hC_eq
      have hq_not_C' : q ∉ C' := fun hqC' ↦ hsq.lt.not_ge (hC'.mem_bounds hqC').2
      rw [Finset.erase_insert hq_not_C']
      obtain ⟨m, z, hz0, hzlast, hcov_z, hmemC', hC'mem⟩ := hC'.exists_covBy_seq
      have hsU₂ : s'.val ∈ U₂ := (isAdmissibleDecomposition_iff.mp hadm).2.2 hsA hq hsq.lt.le
      have htight := markedTransfer_sum_markedSatChain_eq hmark hadm hsU₂ hC' v
        m z hz0 hzlast hcov_z hmemC' hC'mem fun i w hwz _ ↦ by
          obtain ⟨w₁, hw₁⟩ := (Finite.to_wellFoundedGT (α := P)).exists_maximal
            {u : P | w ≤ u ∧ u < z i.succ} ⟨w, le_rfl, hwz⟩
          by_cases hw₁_eq : w₁ = z i.castSucc
          · exact mem_markedOrderPolytope.mp hv (hw₁_eq ▸ hw₁.prop.1)
          · exfalso
            have hw₁_cov : w₁ ⋖ z i.succ := ⟨hw₁.prop.2, fun u hwu huz ↦
              hwu.not_ge (hw₁.le_of_ge ⟨hw₁.prop.1.trans hwu.le, huz⟩ hwu.le)⟩
            have hz_strict : StrictMono z :=
              Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hcov_z j).lt
            let seqZ : Fin (m + 1) → {p : P // p ∉ A} := fun j ↦
              ⟨z j.succ, let ⟨u, _, huEq⟩ := hmemC' j; huEq ▸ u.property⟩
            have hbase : ∃ a₂ C₂, IsMarkedSatChain P A (seqZ i) a₂ C₂ ∧
                w₁ ∈ insert a₂.val (C₂.image Subtype.val) := by
              by_cases hw₁A : w₁ ∈ A
              · exact ⟨⟨w₁, hw₁A⟩, {seqZ i}, isMarkedSatChain_singleton_iff.mpr hw₁_cov,
                  Finset.mem_insert_self _ _⟩
              · obtain ⟨a'', C'', hC''⟩ :=
                  exists_isMarkedSatChain_of_isMarkedPoset hmark ⟨w₁, hw₁A⟩
                exact ⟨a'', insert (seqZ i) C'',
                  isMarkedSatChain_insert_of_covBy hw₁_cov hC'',
                  Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨⟨w₁, hw₁A⟩, Finset.mem_insert_of_mem hC''.mem_self, rfl⟩)⟩
            have hlift : ∀ (d : ℕ) (hd : i.val + d < m + 1),
                ∃ a₂ C₂, IsMarkedSatChain P A (seqZ ⟨i.val + d, hd⟩) a₂ C₂ ∧
                  w₁ ∈ insert a₂.val (C₂.image Subtype.val) := by
              intro d; induction d with
              | zero => intro _; exact hbase
              | succ d ihd =>
                intro hd; obtain ⟨a₂, C₂, h2, hw₁_mem⟩ := ihd (by omega)
                refine ⟨a₂, insert (seqZ ⟨i.val + d + 1, hd⟩) C₂,
                  isMarkedSatChain_insert_of_covBy (hcov_z ⟨i.val + d + 1, hd⟩) h2, ?_⟩
                rcases Finset.mem_insert.mp hw₁_mem with h1 | h2''
                · exact Finset.mem_insert.mpr (Or.inl h1)
                · obtain ⟨u, huC₂, rfl⟩ := Finset.mem_image.mp h2''
                  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
                    (Finset.mem_insert_of_mem huC₂))
            obtain ⟨a₂, C₂, h2, hw₁_mem⟩ := hlift (m - i.val) (by omega)
            have hseq_last : seqZ ⟨i.val + (m - i.val), by omega⟩ = s' := Subtype.ext <| by
              have hidx :
                  (⟨i.val + (m - i.val), by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) :=
                Fin.ext (by dsimp [Fin.last]; omega)
              change z (⟨i.val + (m - i.val), by omega⟩ : Fin (m + 1)).succ = s'.val
              rw [hidx, hzlast]
            have h2' : IsMarkedSatChain P A s' a₂ C₂ := hseq_last ▸ h2
            obtain ⟨ha₂, hC₂⟩ := Prod.mk.inj
              (huniq a₂ (insert q C₂) (isMarkedSatChain_insert_of_covBy hsq h2'))
            subst ha₂
            have hC₂_eq : C₂ = C' := by
              ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
              · exact (Finset.mem_insert.mp ((Finset.ext_iff.mp hC₂ u).mp
                  (Finset.mem_insert_of_mem hu))).resolve_left fun h ↦
                  hsq.lt.not_ge (h ▸ (h2'.mem_bounds hu).2)
              · exact (Finset.mem_insert.mp ((Finset.ext_iff.mp hC₂ u).mpr
                  (Finset.mem_insert_of_mem hu))).resolve_left fun h ↦
                  hsq.lt.not_ge (h ▸ (hC'.mem_bounds hu).2)
            subst hC₂_eq
            have hw₁_range : ∃ r : Fin (m + 2), z r = w₁ := by
              rcases Finset.mem_insert.mp hw₁_mem with h1 | h2''
              · exact ⟨0, hz0.trans h1.symm⟩
              · obtain ⟨u, huC', rfl⟩ := Finset.mem_image.mp h2''
                obtain ⟨j, hj⟩ := hC'mem u huC'; exact ⟨j.succ, hj⟩
            obtain ⟨r, rfl⟩ := hw₁_range
            have hr_le : r ≤ i.castSucc :=
              Nat.lt_succ_iff.mp (hz_strict.lt_iff_lt.mp hw₁.prop.2)
            have hz_gt : ¬ z r < z i.castSucc := fun hlt ↦ hw₁_cov.2 hlt (hcov_z i).lt
            have hi_le : i.castSucc ≤ r := not_lt.mp fun hlt ↦ hz_gt (hz_strict hlt)
            exact hw₁_eq (congrArg z (le_antisymm hr_le hi_le))
      change lam a' + ∑ w ∈ C', markedTransfer A lam U₂ v w = markedExtend A lam v s at htight
      linarith
  exact le_antisymm hle hge

private lemma exists_affineEquiv_of_unique_satChain {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q)
    (hcnt : markedSatChainCount P A q = 1) :
    ∃ (e : ({p : P // p ∉ A} → ℝ) ≃ᵃ[ℝ] ({p : P // p ∉ A} → ℝ))
      (L : ({p : P // p ∉ A} → ℤ) ≃+ ({p : P // p ∉ A} → ℤ)),
      (∀ z : {p : P // p ∉ A} → ℤ,
        e.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (L z j : ℝ)) ∧
      (∀ (lamZ : A → ℤ), (∀ a, lam a = (lamZ a : ℝ)) →
        ∃ w : {p : P // p ∉ A} → ℤ, e 0 = fun j ↦ (w j : ℝ)) ∧
      e '' markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}) =
        markedChainOrderPolytope P A lam U₁ U₂ := by
  classical
  have hcnt' :
      Nat.card {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q ac.1 ac.2} = 1 :=
    (markedSatChainCount_def P A q) ▸ hcnt
  have h1 := Nat.card_eq_one_iff_unique.mp hcnt'
  let x₀ := Classical.choice h1.2
  let a₀ := x₀.val.1; let C₀ := x₀.val.2; have hC₀ := x₀.property
  have huniq' : ∀ a C, IsMarkedSatChain P A q a C → (a, C) = (a₀, C₀) := fun a C hC ↦
    congrArg Subtype.val (h1.1.elim ⟨(a, C), hC⟩ x₀)
  let Lℝ : (({p : P // p ∉ A} → ℝ) →ₗ[ℝ] ℝ) :=
    { toFun := fun y ↦ -∑ w ∈ C₀.erase q, y w
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
      map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
  let Lℤ : (({p : P // p ∉ A} → ℤ) →+ ℤ) :=
    { toFun := fun z ↦ -∑ w ∈ C₀.erase q, z w, map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring }
  obtain ⟨⟨e, L⟩, hlin, happ⟩ := coordShearAffineEquiv q 1 1 (mul_one 1) (mul_one 1)
    Int.cast_one (-lam a₀) Lℝ Lℤ
    (fun y a ↦ congrArg Neg.neg
      (Finset.sum_congr rfl fun w hw ↦ by simp only [Finset.ne_of_mem_erase hw, ↓reduceIte]))
    (fun z a ↦ congrArg Neg.neg
      (Finset.sum_congr rfl fun w hw ↦ by simp only [Finset.ne_of_mem_erase hw, ↓reduceIte]))
    (fun z ↦ by simp [Lℝ, Lℤ])
  have hadm' := isAdmissibleDecomposition_insert_sdiff hadm hqmax
  have he_phi : ∀ v ∈ markedOrderPolytope P A lam,
      e (markedTransfer A lam (U₂ \ {q.val}) v) = markedTransfer A lam U₂ v := fun v hv ↦ by
    funext u; rw [happ]
    by_cases huq : u = q
    · subst huq
      have hsum_eq : ∑ w ∈ C₀.erase u, markedTransfer A lam (U₂ \ {u.val}) v w =
          ∑ w ∈ C₀.erase u, markedTransfer A lam U₂ v w :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hwu₂ : w.val ∈ U₂ := hC₀.mem_u₂ hadm hq w (Finset.mem_of_mem_erase hw)
          have hwu₂' : w.val ∈ U₂ \ {u.val} :=
            ⟨hwu₂, fun h ↦ Finset.ne_of_mem_erase hw (Subtype.ext h)⟩
          rw [markedTransfer_of_mem_u₂ hwu₂', markedTransfer_of_mem_u₂ hwu₂]
      have hu_not : u.val ∉ U₂ \ {u.val} := fun h ↦ h.2 rfl
      simp only [↓reduceIte, one_mul, Lℝ, LinearMap.coe_mk, AddHom.coe_mk, hsum_eq,
        markedTransfer_of_notMem_u₂ hu_not, markedTransfer_of_mem_u₂ hq]
      have hsup := unique_satChain_sum_eq hmark hadm hq hC₀ huniq' hv
      rw [← Finset.add_sum_erase C₀ _ hC₀.mem_self, markedTransfer_of_mem_u₂ hq,
        markedExtend_of_notMem u.property] at hsup
      linarith
    · simp only [huq, ↓reduceIte]; have hne : u.val ≠ q.val := fun h ↦ huq (Subtype.ext h)
      by_cases hu₂ : u.val ∈ U₂
      · rw [markedTransfer_of_mem_u₂ (show u.val ∈ U₂ \ {q.val} from ⟨hu₂, hne⟩),
          markedTransfer_of_mem_u₂ hu₂]
      · rw [markedTransfer_of_notMem_u₂ (show u.val ∉ U₂ \ {q.val} from fun h ↦ hu₂ h.1),
          markedTransfer_of_notMem_u₂ hu₂]
  refine ⟨e, L, hlin,
    fun lamZ hlamZ ↦ ⟨fun u ↦ if u = q then -lamZ a₀ else 0, funext fun u ↦ by
      rw [happ]; by_cases huq : u = q <;> simp [huq, Lℝ, hlamZ]⟩, ?_⟩
  ext x; simp only [Set.mem_image]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    let v := ((markedTransferEquiv hmark hadm').symm ⟨y, hy⟩).val
    have hv := ((markedTransferEquiv hmark hadm').symm ⟨y, hy⟩).property
    have hvy : markedTransfer A lam (U₂ \ {q.val}) v = y :=
      congrArg Subtype.val ((markedTransferEquiv hmark hadm').apply_symm_apply ⟨y, hy⟩)
    rw [← hvy, he_phi v hv]; exact markedTransfer_mem_markedChainOrderPolytope hmark hadm hv
  · let v := ((markedTransferEquiv hmark hadm).symm ⟨x, hx⟩).val
    have hv := ((markedTransferEquiv hmark hadm).symm ⟨x, hx⟩).property
    have hvx : markedTransfer A lam U₂ v = x :=
      congrArg Subtype.val ((markedTransferEquiv hmark hadm).apply_symm_apply ⟨x, hx⟩)
    exact ⟨markedTransfer A lam (U₂ \ {q.val}) v,
      markedTransfer_mem_markedChainOrderPolytope hmark hadm' hv, (he_phi v hv).trans hvx⟩

private lemma exists_affineEquiv_of_unique_upperCover {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q)
    (hcnt : markedUpperCoverCount P q = 1) :
    ∃ (e : ({p : P // p ∉ A} → ℝ) ≃ᵃ[ℝ] ({p : P // p ∉ A} → ℝ))
      (L : ({p : P // p ∉ A} → ℤ) ≃+ ({p : P // p ∉ A} → ℤ)),
      (∀ z : {p : P // p ∉ A} → ℤ,
        e.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (L z j : ℝ)) ∧
      (∀ (lamZ : A → ℤ), (∀ a, lam a = (lamZ a : ℝ)) →
        ∃ w : {p : P // p ∉ A} → ℤ, e 0 = fun j ↦ (w j : ℝ)) ∧
      e '' markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}) =
        markedChainOrderPolytope P A lam U₁ U₂ := by
  classical
  have hcnt' : Nat.card {r : P // q.val ⋖ r} = 1 := (markedUpperCoverCount_def P q) ▸ hcnt
  have h1 := Nat.card_eq_one_iff_unique.mp hcnt'
  let x₀ := Classical.choice h1.2
  let r₀ := x₀.val; have hqr₀ := x₀.property
  have hr₀_uniq : ∀ r : P, q.val ⋖ r → r = r₀ := fun r hqr ↦
    congrArg Subtype.val (h1.1.elim ⟨r, hqr⟩ x₀)
  have hr₀_union : r₀ ∈ U₁ ∪ A := by
    by_cases hrA : r₀ ∈ A
    · exact Or.inr hrA
    · refine Or.inl ((hadm.mem_u₁_or_mem_u₂_of_notMem hrA).resolve_right fun hr₂ ↦ ?_)
      exact hqr₀.ne (congrArg Subtype.val (hqmax ⟨r₀, hrA⟩ hr₂ hqr₀.lt.le)).symm
  let dualℤ (z : {p : P // p ∉ A} → ℤ) : ℤ :=
    @dite ℤ (r₀ ∈ A) (Classical.propDecidable _) (fun _ ↦ 0) (fun hr ↦ z ⟨r₀, hr⟩)
  let Lℤ : (({p : P // p ∉ A} → ℤ) →+ ℤ) :=
    { toFun := dualℤ, map_zero' := by dsimp [dualℤ]; split_ifs <;> rfl
      map_add' := fun x y ↦ by dsimp [dualℤ]; split_ifs <;> simp }
  obtain ⟨⟨e, L⟩, hlin, happ⟩ :=
    coordShearAffineEquiv q (-1) (-1) (by ring) (by ring) (by norm_num)
      (markedExtendConst A lam r₀) (markedExtendLinear A r₀) Lℤ
      (fun y a ↦ by
        by_cases hrA : r₀ ∈ A
        · simp [markedExtendLinear, hrA]
        · have hne : (⟨r₀, hrA⟩ : {p : P // p ∉ A}) ≠ q :=
            fun h ↦ hqr₀.ne (congrArg Subtype.val h).symm
          simp [markedExtendLinear, hrA, hne])
      (fun z a ↦ by
        dsimp [Lℤ, dualℤ]
        by_cases hrA : r₀ ∈ A
        · simp [hrA]
        · have hne : (⟨r₀, hrA⟩ : {p : P // p ∉ A}) ≠ q :=
            fun h ↦ hqr₀.ne (congrArg Subtype.val h).symm
          simp [hrA, hne])
      (fun z ↦ by
        dsimp [Lℤ, dualℤ]; by_cases hrA : r₀ ∈ A <;> simp [markedExtendLinear, hrA])
  have hadm' := isAdmissibleDecomposition_insert_sdiff hadm hqmax
  have hadm_lower := (isAdmissibleDecomposition_iff.mp hadm).2.2
  have he_app (x : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) :
      e x u = if u = q then markedExtend A lam x r₀ - x q else x u := by
    rw [happ]; by_cases huq : u = q
    · subst huq; simp only [↓reduceIte, markedExtend_eq_linear_add_const]; ring
    · simp [huq]
  have he_ext_ne : ∀ (x : {p : P // p ∉ A} → ℝ) {r : P}, r ≠ q.val →
      markedExtend A lam (e x) r = markedExtend A lam x r := fun x {r} hrq ↦ by
    by_cases hrA : r ∈ A
    · simp [hrA]
    · have hne : (⟨r, hrA⟩ : {p : P // p ∉ A}) ≠ q := fun h ↦ hrq (congrArg Subtype.val h)
      simp [markedExtend_of_notMem hrA, he_app, hne]
  have hmem_iff : ∀ x : {p : P // p ∉ A} → ℝ,
      x ∈ markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}) ↔
        e x ∈ markedChainOrderPolytope P A lam U₁ U₂ := by
    intro x
    rw [markedChainOrderPolytope_eq_minimal_defining hadm',
      markedChainOrderPolytope_eq_minimal_defining hadm]
    simp only [Set.mem_ofPred_eq]
    have mem_ins (z : P) (hz : z ∈ U₁ ∪ A) : z ∈ insert q.val U₁ ∪ A :=
      hz.imp_left (Set.mem_insert_of_mem _)
    refine ⟨fun hx k ↦ ?_, fun hex k ↦ ?_⟩
    · cases k with
      | zero u hu =>
        rw [markedMinimalDefining_zero, he_app]
        by_cases huq : u = q
        · subst huq
          have hcov_r₀ := hx (.cov u.val r₀
            (Set.mem_union_left A (Set.mem_insert u.val U₁)) (mem_ins r₀ hr₀_union) hqr₀)
          rw [markedMinimalDefining_cov, markedExtend_of_notMem u.property] at hcov_r₀
          simp only [↓reduceIte]; linarith
        · have hz := hx (.zero u
            (show u.val ∈ U₂ \ {q.val} from ⟨hu, fun h ↦ huq (Subtype.ext h)⟩))
          rw [markedMinimalDefining_zero] at hz
          simp only [huq, ↓reduceIte]; exact hz
      | cov p r hp hr hcov =>
        rw [markedMinimalDefining_cov]
        have hpq : p ≠ q.val := fun h ↦ hp.elim
          (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq)) (hadm.u₂_subset_compl (h ▸ hq))
        have hrq : r ≠ q.val := fun h ↦ hr.elim
          (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq)) (hadm.u₂_subset_compl (h ▸ hq))
        rw [he_ext_ne x hpq, he_ext_ne x hrq]
        have hc := hx (.cov p r (mem_ins p hp) (mem_ins r hr) hcov)
        rwa [markedMinimalDefining_cov] at hc
      | chain u hu r hr hqr a C hC =>
        rw [markedMinimalDefining_chain]
        by_cases huq : u = q
        · subst huq; obtain rfl := hr₀_uniq r hqr
          rw [he_ext_ne x hqr.ne', ← Finset.add_sum_erase C _ hC.mem_self, he_app x u]
          simp only [↓reduceIte]
          have hsum_er : ∑ w ∈ C.erase u, e x w = ∑ w ∈ C.erase u, x w :=
            Finset.sum_congr rfl fun w hw ↦ by
              simp only [he_app, Finset.ne_of_mem_erase hw, ↓reduceIte]
          rw [hsum_er]
          by_cases hsing : C = {u}
          · subst hsing
            have hc := hx (.cov a.val u.val (Set.mem_union_right _ a.property)
              (Set.mem_union_left A (Set.mem_insert u.val U₁))
              (isMarkedSatChain_singleton_iff.mp hC))
            rw [markedMinimalDefining_cov, markedExtend_of_mem a.property,
              markedExtend_of_notMem u.property] at hc
            simp only [Finset.erase_singleton, Finset.sum_empty]; linarith
          · obtain ⟨_, s, _, _, hsu, hCer⟩ := isMarkedSatChain_erase_max hC hsing
            have hc := hx (.chain s
              (show s.val ∈ U₂ \ {u.val} from ⟨hadm_lower s.property hu hsu.lt.le, hsu.ne⟩) u.val
              (Set.mem_union_left A (Set.mem_insert u.val U₁)) hsu a (C.erase u) hCer)
            rw [markedMinimalDefining_chain, markedExtend_of_notMem u.property] at hc; linarith
        · have hrq : r ≠ q.val := fun h ↦ hr.elim
            (hadm.notMem_u₁_of_mem_u₂ (h ▸ hq)) (hadm.u₂_subset_compl (h ▸ hq))
          have hq_not_C : q ∉ C := fun hqC ↦ huq (hqmax u hu (hC.mem_bounds hqC).2)
          have hsum_C : ∑ w ∈ C, e x w = ∑ w ∈ C, x w :=
            Finset.sum_congr rfl fun w hw ↦ by
              simp only [he_app, show w ≠ q from fun h ↦ hq_not_C (h ▸ hw), ↓reduceIte]
          rw [he_ext_ne x hrq, hsum_C]
          have hc := hx (.chain u
            (show u.val ∈ U₂ \ {q.val} from ⟨hu, fun h ↦ huq (Subtype.ext h)⟩) r
            (mem_ins r hr) hqr a C hC)
          rwa [markedMinimalDefining_chain] at hc
    · cases k with
      | zero u hu =>
        have hz := hex (.zero u hu.1)
        rw [markedMinimalDefining_zero, he_app] at hz
        have huq : u ≠ q := fun h ↦ hu.2 (congrArg Subtype.val h)
        simp only [huq, ↓reduceIte] at hz; rwa [markedMinimalDefining_zero]
      | cov p r hp hr hcov =>
        rw [markedMinimalDefining_cov]
        by_cases hpq : p = q.val
        · subst hpq; obtain rfl := hr₀_uniq r hcov
          have hz := hex (.zero q hq)
          rw [markedMinimalDefining_zero, he_app] at hz; simp only [↓reduceIte] at hz
          rw [markedExtend_of_notMem q.property]; linarith
        · by_cases hrq : r = q.val
          · subst hrq
            have hpA : p ∈ A := by
              by_contra hpA
              exact hadm.notMem_u₁_of_mem_u₂ (hadm_lower hpA hq hcov.lt.le)
                ((Set.mem_insert_iff.mp (hp.resolve_right hpA)).resolve_left hpq)
            have hc := hex (.chain q hq r₀ hr₀_union hqr₀ ⟨p, hpA⟩ {q}
              (isMarkedSatChain_singleton_iff.mpr hcov))
            rw [markedMinimalDefining_chain, he_ext_ne x hqr₀.ne', Finset.sum_singleton,
              he_app] at hc
            simp only [↓reduceIte] at hc
            rw [markedExtend_of_mem hpA, markedExtend_of_notMem q.property]; linarith
          · have hc := hex (.cov p r
              ((Set.mem_union p U₁ A).mpr (((Set.mem_union p (insert q.val U₁) A).mp hp).imp_left
                fun h ↦ (Set.mem_insert_iff.mp h).resolve_left hpq))
              ((Set.mem_union r U₁ A).mpr (((Set.mem_union r (insert q.val U₁) A).mp hr).imp_left
                fun h ↦ (Set.mem_insert_iff.mp h).resolve_left hrq)) hcov)
            rwa [markedMinimalDefining_cov, he_ext_ne x hpq, he_ext_ne x hrq] at hc
      | chain u hu r hr hqr a C hC =>
        rw [markedMinimalDefining_chain]
        by_cases hrq : r = q.val
        · subst hrq
          have hq_not_C : q ∉ C := fun hqC ↦ hqr.lt.not_ge (hC.mem_bounds hqC).2
          have hc := hex (.chain q hq r₀ hr₀_union hqr₀ a (insert q C)
            (isMarkedSatChain_insert_of_covBy hqr hC))
          rw [markedMinimalDefining_chain, he_ext_ne x hqr₀.ne', Finset.sum_insert hq_not_C,
            he_app] at hc
          simp only [↓reduceIte] at hc
          have hsum_C : ∑ w ∈ C, e x w = ∑ w ∈ C, x w :=
            Finset.sum_congr rfl fun w hw ↦ by
              simp only [he_app, show w ≠ q from fun h ↦ hq_not_C (h ▸ hw), ↓reduceIte]
          rw [hsum_C] at hc; rw [markedExtend_of_notMem q.property]; linarith
        · have hq_not_C : q ∉ C := fun hqC ↦ hu.2 <| congrArg Subtype.val <|
            hqmax u hu.1 (hC.mem_bounds hqC).2
          have hsum_C : ∑ w ∈ C, e x w = ∑ w ∈ C, x w :=
            Finset.sum_congr rfl fun w hw ↦ by
              simp only [he_app, show w ≠ q from fun h ↦ hq_not_C (h ▸ hw), ↓reduceIte]
          have hc := hex (.chain u hu.1 r
            ((Set.mem_union r U₁ A).mpr (((Set.mem_union r (insert q.val U₁) A).mp hr).imp_left
              fun h ↦ (Set.mem_insert_iff.mp h).resolve_left hrq)) hqr a C hC)
          rwa [markedMinimalDefining_chain, he_ext_ne x hrq, hsum_C] at hc
  refine ⟨e, L, hlin,
    fun lamZ hlamZ ↦ ⟨fun u ↦ if u = q then
        @dite ℤ (r₀ ∈ A) (Classical.propDecidable _) (fun hr ↦ lamZ ⟨r₀, hr⟩) (fun _ ↦ 0)
      else 0, funext fun u ↦ by
        rw [he_app]; by_cases huq : u = q
        · subst huq; by_cases hrA : r₀ ∈ A <;> simp [hrA, hlamZ]
        · simp [huq]⟩, ?_⟩
  ext y; simp only [Set.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hmem_iff x).mp hx,
    fun hy ↦ ⟨e.symm y, (hmem_iff (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩⟩

/-- **Non-Star Affine Equivalence**: if `q` is maximal in `U₂` and is not a marked star element,
then `Order.markedChainOrderPolytope P A lam (insert q.1 U₁) (U₂ \ {q.1})` is affinely equivalent
to `Order.markedChainOrderPolytope P A lam U₁ U₂` via an integer-linear transformation. -/
theorem exists_affineEquiv_markedChainOrderPolytope_of_not_isMarkedStarElement
    {P : Type*} [PartialOrder P] [Finite P] {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q)
    (hnstar : ¬ IsMarkedStarElement P A q) :
    ∃ (e : ({p : P // p ∉ A} → ℝ) ≃ᵃ[ℝ] ({p : P // p ∉ A} → ℝ))
      (L : ({p : P // p ∉ A} → ℤ) ≃+ ({p : P // p ∉ A} → ℤ)),
      (∀ z : {p : P // p ∉ A} → ℤ,
        e.linear (fun i ↦ (z i : ℝ)) = fun j ↦ (L z j : ℝ)) ∧
      (∀ (lamZ : A → ℤ), (∀ a, lam a = (lamZ a : ℝ)) →
        ∃ w : {p : P // p ∉ A} → ℤ, e 0 = fun j ↦ (w j : ℝ)) ∧
      e '' markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}) =
        markedChainOrderPolytope P A lam U₁ U₂ := by
  have hc1 := one_le_markedSatChainCount P hmark q
  have hd1 := one_le_markedUpperCoverCount P hmark q
  rw [isMarkedStarElement_iff] at hnstar
  by_cases hc : markedSatChainCount P A q = 1
  · exact exists_affineEquiv_of_unique_satChain hmark hadm hq hqmax hc
  · have hd : markedUpperCoverCount P q = 1 := by omega
    exact exists_affineEquiv_of_unique_upperCover hadm hq hqmax hd

/-- **Non-Star Unimodular Equivalence**: when `lam` takes integer values and `q` is a maximal
non-star element of `U₂`, `Order.markedChainOrderPolytope P A lam (insert q.1 U₁) (U₂ \ {q.1})`
and `Order.markedChainOrderPolytope P A lam U₁ U₂` are unimodularly equivalent. -/
theorem unimodularlyEquivalent_markedChainOrderPolytope_of_not_isMarkedStarElement
    {P : Type*} [PartialOrder P] [Finite P] {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hmark : IsMarkedPoset P A lam) (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q)
    (hnstar : ¬ IsMarkedStarElement P A q)
    (hlamZ : ∃ lamZ : A → ℤ, ∀ a : A, lam a = (lamZ a : ℝ)) :
    Convex.UnimodularlyEquivalent
      (markedChainOrderPolytope P A lam (insert q.val U₁) (U₂ \ {q.val}))
      (markedChainOrderPolytope P A lam U₁ U₂) := by
  obtain ⟨e, L, hL, hw0, himg⟩ :=
    exists_affineEquiv_markedChainOrderPolytope_of_not_isMarkedStarElement
      hmark hadm hq hqmax hnstar
  obtain ⟨lamZ, hlamZ⟩ := hlamZ
  obtain ⟨w, hw⟩ := hw0 lamZ hlamZ
  exact ⟨e, L, w, hL, hw, himg⟩

end NonStarEquivalence

/-! ### Concrete positive and negative unimodular-equivalence witnesses -/

section ConcreteWitnesses

/-- Concrete non-star unimodular equivalence on `(Fin 5, {0, 2, 4}, a ↦ a)`: the marked order
polytope is unimodularly equivalent to the mixed marked chain-order polytope for `({3}, {1})`. -/
theorem unimodularlyEquivalent_markedChainOrderPolytope_fin_five :
    Convex.UnimodularlyEquivalent
      (markedOrderPolytope (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking)
      (markedChainOrderPolytope (Fin 5) finFiveInteriorMarkedSet
        finFiveInteriorMarking {3} {1}) := by
  let q : {p : Fin 5 // p ∉ finFiveInteriorMarkedSet} :=
    ⟨1, by simp [finFiveInteriorMarkedSet_def]⟩
  have hU₁ : insert (1 : Fin 5) {3} = finFiveInteriorMarkedSetᶜ := by
    ext x; fin_cases x <;> simp [finFiveInteriorMarkedSet_def]
  have hord : markedOrderPolytope (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking =
      markedChainOrderPolytope (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking
        (insert q.val {3}) ({1} \ {q.val}) := by
    change markedOrderPolytope _ _ _ = markedChainOrderPolytope _ _ _ (insert 1 {3}) ({1} \ {1})
    rw [hU₁, Set.sdiff_self, markedChainOrderPolytope_compl_empty]
  rw [hord]
  exact unimodularlyEquivalent_markedChainOrderPolytope_of_not_isMarkedStarElement
    (isRegularMarkedPoset_iff.mp isRegularMarkedPoset_fin_five).1
    isAdmissibleDecomposition_fin_five
    (q := q) (Set.mem_singleton 1) (fun u hu _ ↦ Subtype.ext (Set.mem_singleton_iff.mp hu))
    (not_isMarkedStarElement_of_linearOrder (Fin 5) q)
    ⟨fun a ↦ (a.val.val : ℤ), fun a ↦ by simp [finFiveInteriorMarking_def]⟩

/-- Negative unimodular-equivalence witness on `(WithBotTop PosetX, {⊥, ⊤}, (0, 1))`: the marked
order polytope and marked chain polytope are not unimodularly equivalent, obstructed by the
unique marked star element `PosetX.c`. -/
theorem not_unimodularlyEquivalent_markedOrderPolytope_markedChainPolytope_withBotTop_posetX :
    ¬ Convex.UnimodularlyEquivalent
      (markedOrderPolytope (WithBotTop PosetX)
        (withBotTopMarkedSet PosetX) (withBotTopMarking PosetX))
      (markedChainPolytope (WithBotTop PosetX)
        (withBotTopMarkedSet PosetX) (withBotTopMarking PosetX)) := fun h ↦ by
  have : Finite {z : WithBotTop PosetX // z ∉ withBotTopMarkedSet PosetX} :=
    Finite.of_injective withBotTopUnmarkedVal fun u v huv ↦
      Subtype.ext (by rw [← coe_withBotTopUnmarkedVal u, ← coe_withBotTopUnmarkedVal v, huv])
  have := Fintype.ofFinite {z : WithBotTop PosetX // z ∉ withBotTopMarkedSet PosetX}
  have h4 := h.faceCount_eq 4
  have ho := Convex.faceCount_image_affineEquiv (withBotTopUnmarkedEquiv PosetX)
    (markedOrderPolytope (WithBotTop PosetX)
      (withBotTopMarkedSet PosetX) (withBotTopMarking PosetX)) 4
  have hc := Convex.faceCount_image_affineEquiv (withBotTopUnmarkedEquiv PosetX)
    (markedChainPolytope (WithBotTop PosetX)
      (withBotTopMarkedSet PosetX) (withBotTopMarking PosetX)) 4
  rw [image_withBotTopUnmarkedEquiv_markedOrderPolytope, faceCount_orderPolytope_posetX_four]
    at ho
  rw [image_withBotTopUnmarkedEquiv_markedChainPolytope, faceCount_chainPolytope_posetX_four]
    at hc
  omega

end ConcreteWitnesses

end Order
