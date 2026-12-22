module

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Basic
public import TauCeti.Combinatorics.Young.Rect.Partitions

/-!
# Generalized Dual Cauchy Identity for Multivariate Monic Polynomials

This module proves the generalized dual Cauchy identity for arbitrary monic polynomial families
$\varphi = (\varphi_k)_{k \ge 0}$ over any commutative ring $R$:
\[
  \prod_{i=0}^{p-1} \prod_{j=0}^{N-1} (t_i - x_j)
  = \sum_{\mu \subseteq (N^p)} (-1)^{|\mu^c|}
    \Phi_\mu(t_0, \dots, t_{p-1}) \, \Phi_{(\mu^c)^t}(x_0, \dots, x_{N-1}),
\]
where $\mu^c$ is the rectangular complement `YoungDiagram.rectComplement μ` of $\mu$ inside
$p \times N$ and $(\mu^c)^t = (\mu^t)^c$ is its transpose.

The proof constructs a universal polynomial family $\varphi^{\mathrm{univ}}_m(X) = X^m + \sum_{r<m}
u_{m,r} X^r$ over $\mathbb{Z}[(u_{m,r})_{m,r}]$, combines Laplace expansion of the $(p + N) \times
(p + N)$ Vandermonde-evaluation matrix with
`MvPolynomial.det_eval_monic_orderEmb_eq_vandermonde_mul`, cancels the Vandermonde factors
$\Delta(t)\Delta(x)$ in the polynomial domain, and specializes via coefficient evaluation to any
commutative ring $R$.

## Main declarations

- `MvPolynomial.multivariateMonicPoly_dual_cauchy`: universal dual Cauchy identity in
  `MvPolynomial (Fin p ⊕ Fin N) R`.
- `MvPolynomial.aeval_multivariateMonicPoly_dual_cauchy`: evaluated form in any commutative
  `R`-algebra `S`.
- `MvPolynomial.diagramSchurPoly_dual_cauchy`: box-complement Schur specialization.

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset MvPolynomial TauCeti
open scoped Polynomial

public section

namespace MvPolynomial

section DualCauchy

private lemma complOrderEmb_card {p N : ℕ} (z : Fin p ↪o Fin (p + N)) :
    (Finset.univ.image z)ᶜ.card = N := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ z.injective,
    Finset.card_univ, Fintype.card_fin]
  omega

private def complOrderEmb {p N : ℕ} (z : Fin p ↪o Fin (p + N)) : Fin N ↪o Fin (p + N) :=
  (Finset.univ.image z)ᶜ.orderEmbOfFin (complOrderEmb_card z)

private lemma complOrderEmb_notMem_range {p N : ℕ} (z : Fin p ↪o Fin (p + N)) (j : Fin N) :
    complOrderEmb z j ∉ Set.range z := by
  intro ⟨i, hi⟩
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ.image z)ᶜ (complOrderEmb_card z) j
  rw [Finset.mem_compl, Finset.mem_image] at hmem
  exact hmem ⟨i, Finset.mem_univ i, hi⟩

private lemma complOrderEmb_mem_range_iff {p N : ℕ} (z : Fin p ↪o Fin (p + N))
    (k : Fin (p + N)) : k ∈ Set.range (complOrderEmb z) ↔ k ∉ Set.range z := by
  rw [complOrderEmb, Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_compl, Finset.mem_image]
  simp [Set.mem_range]

private noncomputable def laplacePerm {p N : ℕ} (z : Fin p ↪o Fin (p + N)) :
    Equiv.Perm (Fin (p + N)) :=
  finSumFinEquiv.symm.trans (Equiv.ofBijective (Sum.elim z (complOrderEmb z))
    ⟨by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · exact congrArg Sum.inl (z.injective h)
      · exact absurd ⟨i₁, h⟩ (complOrderEmb_notMem_range z j₂)
      · exact absurd ⟨i₂, h.symm⟩ (complOrderEmb_notMem_range z j₁)
      · exact congrArg Sum.inr ((complOrderEmb z).injective h),
    fun k ↦ by
      by_cases hk : k ∈ Set.range z
      · obtain ⟨i, rfl⟩ := hk; exact ⟨Sum.inl i, rfl⟩
      · obtain ⟨j, hj⟩ := (complOrderEmb_mem_range_iff z k).mpr hk; exact ⟨Sum.inr j, hj⟩⟩)

private lemma laplacePerm_inl {p N : ℕ} (z : Fin p ↪o Fin (p + N)) (i : Fin p) :
    laplacePerm z (finSumFinEquiv (.inl i)) = z i := by
  simp only [laplacePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private lemma laplacePerm_inr {p N : ℕ} (z : Fin p ↪o Fin (p + N)) (j : Fin N) :
    laplacePerm z (finSumFinEquiv (.inr j)) = complOrderEmb z j := by
  simp only [laplacePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem det_laplace_fin_sum {S : Type*} [CommRing S] {p N : ℕ}
    (A : Matrix (Fin (p + N)) (Fin p ⊕ Fin N) S) :
    (A.submatrix id finSumFinEquiv.symm).det =
      ∑ z : Fin p ↪o Fin (p + N),
        ((Equiv.Perm.sign (laplacePerm z) : ℤ) : S) *
          (A.submatrix z Sum.inl).det * (A.submatrix (complOrderEmb z) Sum.inr).det := by
  classical
  rw [Matrix.det_apply]
  let toPerm (z : Fin p ↪o Fin (p + N)) (π₁ : Equiv.Perm (Fin p)) (π₂ : Equiv.Perm (Fin N)) :
      Equiv.Perm (Fin (p + N)) :=
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans finSumFinEquiv)).trans (laplacePerm z)
  have hbij : Function.Bijective
      (fun x : (Fin p ↪o Fin (p + N)) × Equiv.Perm (Fin p) × Equiv.Perm (Fin N) ↦
        toPerm x.1 x.2.1 x.2.2) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨z₁, π₁, π₂⟩ ⟨z₂, σ₁, σ₂⟩ h
      have himg : Finset.univ.image z₁ = Finset.univ.image z₂ := by
        ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
        · rintro ⟨i, rfl⟩
          have h' := DFunLike.congr_fun h (finSumFinEquiv (.inl (π₁.symm i)))
          simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.apply_symm_apply, laplacePerm_inl] at h'
          exact ⟨σ₁ (π₁.symm i), h'.symm⟩
        · rintro ⟨i, rfl⟩
          have h' := DFunLike.congr_fun h (finSumFinEquiv (.inl (σ₁.symm i)))
          simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.apply_symm_apply, laplacePerm_inl] at h'
          exact ⟨π₁ (σ₁.symm i), h'⟩
      have hz : z₁ = z₂ := by
        have hcard : (Finset.univ.image z₂).card = p := by
          rw [Finset.card_image_of_injective _ z₂.injective, Finset.card_univ, Fintype.card_fin]
        exact (Finset.orderEmbOfFin_unique' hcard fun a ↦ by
          rw [← himg]; exact Finset.mem_image_of_mem _ (mem_univ _)).trans
          (Finset.orderEmbOfFin_unique' hcard fun a ↦ Finset.mem_image_of_mem _ (mem_univ _)).symm
      subst hz
      have hπ1 : π₁ = σ₁ := Equiv.ext fun i ↦ z₁.injective <| by
        simpa [toPerm, laplacePerm_inl] using DFunLike.congr_fun h (finSumFinEquiv (.inl i))
      have hπ2 : π₂ = σ₂ := Equiv.ext fun j ↦ (complOrderEmb z₁).injective <| by
        simpa [toPerm, laplacePerm_inr] using DFunLike.congr_fun h (finSumFinEquiv (.inr j))
      exact Prod.ext rfl (Prod.ext hπ1 hπ2)
    · intro σ
      let s := Finset.univ.image fun i : Fin p ↦ σ (finSumFinEquiv (.inl i))
      have hs : s.card = p := by
        rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ Sum.inl_injective (finSumFinEquiv.injective (σ.injective h))),
          Finset.card_univ, Fintype.card_fin]
      let z := s.orderEmbOfFin hs
      have h1_inj : Function.Injective (fun i : Fin p ↦
          (s.orderIsoOfFin hs).symm ⟨σ (finSumFinEquiv (.inl i)),
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) := fun i₁ i₂ h ↦ by
        have h' := congrArg (fun x ↦ (s.orderIsoOfFin hs x).val) h
        simp only [OrderIso.apply_symm_apply] at h'
        exact Sum.inl_injective (finSumFinEquiv.injective (σ.injective h'))
      have h1_bij : Function.Bijective (fun i : Fin p ↦
          (s.orderIsoOfFin hs).symm ⟨σ (finSumFinEquiv (.inl i)),
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) :=
        ⟨h1_inj, Finite.injective_iff_surjective.mp h1_inj⟩
      have hsc : sᶜ.card = N := by rw [Finset.card_compl, Fintype.card_fin, hs]; omega
      have h2_mem (j : Fin N) : σ (finSumFinEquiv (.inr j)) ∈ sᶜ := by
        rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨i, -, hi⟩
        exact absurd (finSumFinEquiv.injective (σ.injective hi)) (by simp)
      have h2_inj : Function.Injective (fun j : Fin N ↦
          (sᶜ.orderIsoOfFin hsc).symm ⟨σ (finSumFinEquiv (.inr j)), h2_mem j⟩) := fun j₁ j₂ h ↦ by
        have h' := congrArg (fun x ↦ (sᶜ.orderIsoOfFin hsc x).val) h
        simp only [OrderIso.apply_symm_apply] at h'
        exact Sum.inr_injective (finSumFinEquiv.injective (σ.injective h'))
      have h2_bij : Function.Bijective (fun j : Fin N ↦
          (sᶜ.orderIsoOfFin hsc).symm ⟨σ (finSumFinEquiv (.inr j)), h2_mem j⟩) :=
        ⟨h2_inj, Finite.injective_iff_surjective.mp h2_inj⟩
      refine ⟨⟨z, Equiv.ofBijective _ h1_bij, Equiv.ofBijective _ h2_bij⟩, ?_⟩
      ext k; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective k
      rcases a with i | j
      · simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inl, laplacePerm_inl, z]
        rw [Equiv.ofBijective_apply, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      · have hcompl_eq : complOrderEmb z = sᶜ.orderEmbOfFin hsc :=
          Finset.orderEmbOfFin_unique' _ fun j' ↦ by
            rw [Finset.mem_compl]; simpa [s, z] using complOrderEmb_notMem_range z j'
        simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
          Sum.map_inr, laplacePerm_inr, hcompl_eq]
        rw [Equiv.ofBijective_apply, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  let e := Equiv.ofBijective _ hbij
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_prod_type, Matrix.det_apply, Matrix.det_apply,
    mul_sum (s := univ) (a := ((Equiv.Perm.sign (laplacePerm z) : ℤ) : S)), sum_mul]
  refine sum_congr rfl fun π₁ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun π₂ _ ↦ ?_
  have he_eq : e ⟨z, π₁, π₂⟩ = toPerm z π₁ π₂ := rfl
  have hsign : Equiv.Perm.sign (toPerm z π₁ π₂) =
      Equiv.Perm.sign (laplacePerm z) * Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ := by
    change Equiv.Perm.sign ((laplacePerm z) *
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans finSumFinEquiv))) = _
    rw [Equiv.Perm.sign_mul, ← Equiv.trans_assoc, Equiv.Perm.sign_symm_trans_trans,
      Equiv.Perm.sign_sumCongr, mul_assoc]
  have hprod :
      ∏ k : Fin (p + N), A.submatrix id finSumFinEquiv.symm (toPerm z π₁ π₂ k) k =
        (∏ i : Fin p, A (z (π₁ i)) (Sum.inl i)) *
          (∏ j : Fin N, A (complOrderEmb z (π₂ j)) (Sum.inr j)) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ ?_) (prod_congr rfl fun j _ ↦ ?_)
    · simp only [Matrix.submatrix_apply, id_eq, toPerm, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
      rw [laplacePerm_inl]
    · simp only [Matrix.submatrix_apply, id_eq, toPerm, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rw [laplacePerm_inr]
  rw [he_eq, hsign, hprod, Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul,
    zsmul_eq_mul, zsmul_eq_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul]
  simp only [Matrix.submatrix_apply]; ring

private lemma sign_eq_signAux : ∀ {m : ℕ} (f : Equiv.Perm (Fin m)),
    Equiv.Perm.sign f = Equiv.Perm.signAux f
  | 0, f => by rw [Subsingleton.elim f 1, Equiv.Perm.sign_one, Equiv.Perm.signAux_one]
  | 1, f => by rw [Subsingleton.elim f 1, Equiv.Perm.sign_one, Equiv.Perm.signAux_one]
  | k + 2, f => by
    have h := Equiv.Perm.eq_sign_of_surjective_hom
      (s := MonoidHom.mk' (Equiv.Perm.signAux (n := k + 2)) Equiv.Perm.signAux_mul) fun a ↦ by
      rcases Int.units_eq_one_or a with rfl | rfl
      · exact ⟨(1 : Equiv.Perm (Fin (k + 2))), Equiv.Perm.signAux_one (k + 2)⟩
      · exact ⟨Equiv.swap (0 : Fin (k + 2)) 1, Equiv.Perm.signAux_swap Fin.zero_ne_one⟩
    exact (DFunLike.congr_fun h f).symm

private theorem sign_laplacePerm {p N : ℕ} (z : Fin p ↪o Fin (p + N)) :
    Equiv.Perm.sign (laplacePerm z) = (-1 : ℤˣ) ^ (YoungDiagram.ofOrderEmb z).card := by
  rw [sign_eq_signAux, Equiv.Perm.signAux]
  let g : Fin (p + N) → Fin (p + N) → ℤˣ := fun a b ↦
    if b < a then (if laplacePerm z a ≤ laplacePerm z b then -1 else 1) else 1
  have hsplit :
      (∏ x ∈ Equiv.Perm.finPairsLT (p + N),
          if laplacePerm z x.1 ≤ laplacePerm z x.2 then (-1 : ℤˣ) else 1) =
        ∏ a : Fin (p + N), ∏ b : Fin (p + N), g a b := by
    rw [← Fintype.prod_sigma',
      ← Finset.prod_filter (p := fun x : Σ _ : Fin (p + N), Fin (p + N) ↦ x.2 < x.1)]
    exact Finset.prod_congr (by ext x; simp [Equiv.Perm.mem_finPairsLT]) (fun _ _ ↦ rfl)
  rw [hsplit, Fin.prod_univ_add]
  have hL : (∏ i₁ : Fin p, ∏ b : Fin (p + N), g (Fin.castAdd N i₁) b) = 1 := by
    refine prod_eq_one fun i₁ _ ↦ ?_
    rw [Fin.prod_univ_add]
    have h1 : (∏ i₂ : Fin p, g (Fin.castAdd N i₁) (Fin.castAdd N i₂)) = 1 :=
      prod_eq_one fun i₂ _ ↦ by
        dsimp only [g]; split_ifs with hlt h2
        · rw [← finSumFinEquiv_apply_left i₁, ← finSumFinEquiv_apply_left i₂,
            laplacePerm_inl, laplacePerm_inl] at h2
          have hlt' : i₂ < i₁ := by simpa only [Fin.lt_def, Fin.val_castAdd] using hlt
          exact absurd (z.le_iff_le.mp h2) (not_le.mpr hlt')
        · rfl
        · rfl
    have h2 : (∏ j : Fin N, g (Fin.castAdd N i₁) (Fin.natAdd p j)) = 1 :=
      prod_eq_one fun j _ ↦ by
        dsimp only [g]
        exact ite_eq_right (by rw [Fin.not_lt, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
    rw [h1, h2, one_mul]
  have hR : (∏ j : Fin N, ∏ b : Fin (p + N), g (Fin.natAdd p j) b) =
      ∏ i : Fin p, ∏ j : Fin N, if complOrderEmb z j < z i then (-1 : ℤˣ) else 1 := by
    have hinner (j : Fin N) :
        (∏ b : Fin (p + N), g (Fin.natAdd p j) b) =
          ∏ i : Fin p, if complOrderEmb z j < z i then (-1 : ℤˣ) else 1 := by
      rw [Fin.prod_univ_add]
      have hrr : (∏ j₂ : Fin N, g (Fin.natAdd p j) (Fin.natAdd p j₂)) = 1 :=
        prod_eq_one fun j₂ _ ↦ by
          dsimp only [g]; split_ifs with h1 h2
          · rw [← finSumFinEquiv_apply_right j, ← finSumFinEquiv_apply_right j₂,
              laplacePerm_inr, laplacePerm_inr] at h2
            rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at h1
            exact absurd ((complOrderEmb z).le_iff_le.mp h2)
              (not_le.mpr (Fin.lt_def.mpr (Nat.add_lt_add_iff_left.mp h1)))
          · rfl
          · rfl
      rw [hrr, mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      have hlt : Fin.castAdd N i < Fin.natAdd p j := by
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
      have hne : complOrderEmb z j ≠ z i := fun h ↦ complOrderEmb_notMem_range z j ⟨i, h.symm⟩
      dsimp only [g]; rw [ite_eq_left hlt, ← finSumFinEquiv_apply_right j,
        ← finSumFinEquiv_apply_left i, laplacePerm_inr, laplacePerm_inl]
      exact ite_congr (propext ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact (prod_congr rfl fun j _ ↦ hinner j).trans Finset.prod_comm
  rw [hL, one_mul, hR]
  have hcount (i : Fin p) :
      (Finset.univ.filter fun j : Fin N ↦ complOrderEmb z j < z i).card = (z i : ℕ) - (i : ℕ) := by
    classical
    have hpart := (Finset.Iio (z i)).card_filter_add_card_filter_not
      (fun k : Fin (p + N) ↦ k ∈ Set.range z)
    rw [Fin.card_Iio] at hpart
    have hc1 : ((Finset.Iio (z i)).filter fun k ↦ k ∈ Set.range z).card = (i : ℕ) := by
      rw [← Fin.card_Iio i]
      symm
      refine Finset.card_bij (fun a _ ↦ z a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ z.injective h)
        (fun k hk ↦ ?_)
      · simp only [Finset.mem_Iio, Finset.mem_filter, Set.mem_range] at ha ⊢
        exact ⟨z.strictMono ha, ⟨a, rfl⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_Iio, Set.mem_range] at hk
        obtain ⟨hk1, a, rfl⟩ := hk
        exact ⟨a, Finset.mem_Iio.mpr (z.lt_iff_lt.mp hk1), rfl⟩
    let jOf (k : Fin (p + N)) (hk : k ∉ Set.range z) : Fin N :=
      ((complOrderEmb_mem_range_iff z k).mpr hk).choose
    have hjOf (k : Fin (p + N)) (hk : k ∉ Set.range z) : complOrderEmb z (jOf k hk) = k :=
      ((complOrderEmb_mem_range_iff z k).mpr hk).choose_spec
    have hc2 : ((Finset.Iio (z i)).filter fun k ↦ ¬ k ∈ Set.range z).card =
        (Finset.univ.filter fun j : Fin N ↦ complOrderEmb z j < z i).card := by
      refine Finset.card_bij (fun k hk ↦ jOf k (Finset.mem_filter.mp hk).2)
        (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hjOf k (Finset.mem_filter.mp hk).2]
        exact Finset.mem_Iio.mp (Finset.mem_filter.mp hk).1
      · rw [← hjOf k₁ (Finset.mem_filter.mp hk₁).2, ← hjOf k₂ (Finset.mem_filter.mp hk₂).2, h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨complOrderEmb z j, Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hj,
          complOrderEmb_notMem_range z j⟩,
          (complOrderEmb z).injective (hjOf _ (complOrderEmb_notMem_range z j))⟩
    omega
  have hrow (i : Fin p) :
      (∏ j : Fin N, if complOrderEmb z j < z i then (-1 : ℤˣ) else 1) =
        (-1 : ℤˣ) ^ ((z i : ℕ) - (i : ℕ)) := by
    rw [← prod_filter (p := fun j : Fin N ↦ complOrderEmb z j < z i), prod_const, hcount i]
  simp_rw [hrow, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (YoungDiagram.colLen_ofOrderEmb_le z),
    ← Fin.sum_univ_eq_sum_range _ p, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, YoungDiagram.rowLen_ofOrderEmb, Fin.val_rev]
  have := i.isLt; congr 1; omega

private def ofOrderEmbIic {p N : ℕ} (z : Fin p ↪o Fin (p + N)) :
    Set.Iic (YoungDiagram.rect p N) :=
  ⟨YoungDiagram.ofOrderEmb z, YoungDiagram.le_rect_iff.mpr
    ⟨YoungDiagram.colLen_ofOrderEmb_le z, by simpa using YoungDiagram.rowLen_ofOrderEmb_le z⟩⟩

private theorem ofOrderEmb_complOrderEmb {p N : ℕ} (z : Fin p ↪o Fin (p + N)) :
    YoungDiagram.ofOrderEmb (complOrderEmb z) =
      (YoungDiagram.rectComplement (ofOrderEmbIic z)).val.transpose := by
  let μ : Set.Iic (YoungDiagram.rect p N) := ofOrderEmbIic z
  let ν := YoungDiagram.ofOrderEmb (complOrderEmb z)
  let ξ := (YoungDiagram.rectComplement μ).val.transpose
  have hν_col : ν.colLen 0 ≤ N := YoungDiagram.colLen_ofOrderEmb_le _
  have hξ_le : ξ ≤ YoungDiagram.rect N p := by
    rw [← YoungDiagram.transpose_rect p N]
    exact YoungDiagram.transpose_mono (YoungDiagram.rectComplement μ).property
  have hξ_col : ξ.colLen 0 ≤ N := (YoungDiagram.le_rect_iff.mp hξ_le).1
  have hμt_le : μ.val.transpose ≤ YoungDiagram.rect N p := by
    rw [← YoungDiagram.transpose_rect p N]
    exact YoungDiagram.transpose_mono μ.property
  let μt : Set.Iic (YoungDiagram.rect N p) := ⟨μ.val.transpose, hμt_le⟩
  have htr : ξ = (YoungDiagram.rectComplement μt).val := by
    ext ⟨a, b⟩
    simp only [ξ, μt, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      YoungDiagram.mem_rectComplement_iff]
    tauto
  have havoid (i : Fin p) (j : Fin N) : μ.val.betaNumber p i ≠ ξ.betaNumber N j := by
    intro heq
    let k : ℕ := N - 1 - (j : ℕ)
    have hkj : k < N := by have := j.isLt; omega
    have hrev : (j.rev : ℕ) = k := by rw [Fin.val_rev]; have := j.isLt; omega
    have hcolk : μ.val.colLen k ≤ p := by
      have := YoungDiagram.colLen_le_of_le μ.property k
      rwa [YoungDiagram.colLen_rect, ite_eq_left hkj] at this
    have hξj : ξ.betaNumber N j = p - μ.val.colLen k + k := by
      rw [YoungDiagram.betaNumber_def, htr, YoungDiagram.rowLen_rectComplement μt j,
        hrev, YoungDiagram.rowLen_transpose]
    rw [YoungDiagram.betaNumber_def, hξj] at heq
    have hi := i.isLt
    have hsum : μ.val.rowLen i + μ.val.colLen k = (i : ℕ) + k + 1 := by omega
    by_cases hmem : ((i : ℕ), k) ∈ μ.val
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
    · have := Nat.not_lt.mp fun h ↦ hmem (YoungDiagram.mem_iff_lt_rowLen.mpr h)
      have := Nat.not_lt.mp fun h ↦ hmem (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
  let fξ : Fin N → Fin (p + N) := fun j ↦
    ⟨ξ.betaNumber N j.rev, by
      have hj := j.rev.isLt
      have hanti := ξ.rowLen_anti 0 j.rev (Nat.zero_le _)
      have hrow0 : ξ.rowLen 0 ≤ p := (YoungDiagram.le_rect_iff.mp hξ_le).2
      rw [YoungDiagram.betaNumber_def]; omega⟩
  have hcompl_eq : complOrderEmb z = OrderEmbedding.ofStrictMono fξ fun a b hab ↦
      Fin.mk_lt_mk.mpr (ξ.strictAnti_betaNumber N (Fin.rev_lt_rev.mpr hab)) := by
    rw [complOrderEmb]; symm
    refine Finset.orderEmbOfFin_unique' _ fun j ↦ ?_
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨i, -, hi⟩
    have hval := congrArg Fin.val hi
    change (z i : ℕ) = ξ.betaNumber N j.rev at hval
    have hzi : (z i : ℕ) = μ.val.betaNumber p i.rev := by
      nth_rw 1 [← Fin.rev_rev i]
      exact (YoungDiagram.betaNumber_ofOrderEmb z i.rev).symm
    exact havoid i.rev j.rev (hzi.symm.trans hval)
  refine YoungDiagram.eq_of_betaNumber_eq hν_col hξ_col fun j hj ↦ ?_
  have h1 := YoungDiagram.betaNumber_ofOrderEmb (complOrderEmb z) ⟨j, hj⟩
  change ν.betaNumber N j = (complOrderEmb z (⟨j, hj⟩ : Fin N).rev : ℕ) at h1
  rw [hcompl_eq] at h1
  change ν.betaNumber N j = ξ.betaNumber N (⟨j, hj⟩ : Fin N).rev.rev at h1
  rwa [Fin.rev_rev] at h1

private theorem det_vandermonde_append {S : Type*} [CommRing S] {p N : ℕ}
    (t : Fin p → S) (x : Fin N → S) :
    (Matrix.vandermonde (Fin.append t x)).det =
      (-1 : S) ^ (p * N) * (Matrix.vandermonde t).det * (Matrix.vandermonde x).det *
        ∏ i : Fin p, ∏ j : Fin N, (t i - x j) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_add]
  have hIoi (r : Fin (p + N)) :
      ∏ s ∈ Finset.Ioi r, (Fin.append t x s - Fin.append t x r) =
        (∏ i' : Fin p, if r < Fin.castAdd N i' then t i' - Fin.append t x r else 1) *
        (∏ j' : Fin N, if r < Fin.natAdd p j' then x j' - Fin.append t x r else 1) := by
    rw [show Finset.Ioi r = Finset.univ.filter (fun s ↦ r < s) by ext s; simp,
      Finset.prod_filter, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  simp_rw [hIoi, Finset.prod_mul_distrib]
  have hL1 : (∏ i : Fin p, ∏ i' : Fin p,
      if Fin.castAdd N i < Fin.castAdd N i' then t i' - t i else 1) =
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    exact prod_congr (by ext j; simp only [mem_filter, mem_univ, true_and, mem_Ioi,
      Fin.lt_def, Fin.val_castAdd]) fun _ _ ↦ rfl
  have hL2 : (∏ i : Fin p, ∏ j : Fin N, if Fin.castAdd N i < Fin.natAdd p j then x j - t i else 1) =
      (-1 : S) ^ (p * N) * ∏ i : Fin p, ∏ j : Fin N, (t i - x j) := by
    calc (∏ i : Fin p, ∏ j : Fin N, if Fin.castAdd N i < Fin.natAdd p j then x j - t i else 1)
        = ∏ i : Fin p, ∏ j : Fin N, ((-1 : S) * (t i - x j)) :=
          prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
            rw [ite_eq_left (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)]; ring
      _ = (-1 : S) ^ (p * N) * ∏ i : Fin p, ∏ j : Fin N, (t i - x j) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, card_fin, ← pow_mul,
            Nat.mul_comm N p]
  have hR1 : (∏ j : Fin N, ∏ i' : Fin p,
      if Fin.natAdd p j < Fin.castAdd N i' then t i' - x j else 1) = 1 :=
    prod_eq_one fun j _ ↦ prod_eq_one fun i' _ ↦
      ite_eq_right (by rw [Fin.not_lt, Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  have hR2 : (∏ j : Fin N, ∏ j' : Fin N,
      if Fin.natAdd p j < Fin.natAdd p j' then x j' - x j else 1) =
      ∏ j : Fin N, ∏ j' ∈ Finset.Ioi j, (x j' - x j) := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_filter]
    exact prod_congr (by ext j'; simp only [mem_filter, mem_univ, true_and, mem_Ioi,
      Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]) fun _ _ ↦ rfl
  simp only [Fin.append_left, Fin.append_right]
  rw [hL1, hL2, hR1, hR2]; ring

private noncomputable def univMonicPoly (m : ℕ) : Polynomial (MvPolynomial (ℕ × ℕ) ℤ) :=
  (Polynomial.X : Polynomial (MvPolynomial (ℕ × ℕ) ℤ)) ^ m +
    ∑ r ∈ Finset.range m,
      Polynomial.C (MvPolynomial.X (m, r) : MvPolynomial (ℕ × ℕ) ℤ) * Polynomial.X ^ r

private lemma univMonicPoly_natDegree (m : ℕ) : (univMonicPoly m).natDegree = m := by
  cases m with
  | zero => simp [univMonicPoly]
  | succ k =>
    have hlt : (∑ r ∈ Finset.range (k + 1),
        Polynomial.C (MvPolynomial.X (k + 1, r) : MvPolynomial (ℕ × ℕ) ℤ) *
          Polynomial.X ^ r).natDegree < k + 1 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      exact ⟨Nat.succ_pos k, fun r hr ↦ lt_of_le_of_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le r))
        (Finset.mem_range.mp hr)⟩
    rw [univMonicPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]

private lemma univMonicPoly_monic (m : ℕ) : (univMonicPoly m).Monic := by
  have hlt : (∑ r ∈ Finset.range m,
      Polynomial.C (MvPolynomial.X (m, r) : MvPolynomial (ℕ × ℕ) ℤ) * Polynomial.X ^ r).degree <
      ((Polynomial.X : Polynomial (MvPolynomial (ℕ × ℕ) ℤ)) ^ m).degree := by
    rw [Polynomial.degree_X_pow]
    cases m with
    | zero => simp
    | succ k =>
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr ?_)
      exact fun r hr ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hr))
  exact (Polynomial.monic_X_pow m).add_of_left hlt

private theorem multivariateMonicPoly_dual_cauchy_univ (p N : ℕ) :
    ∏ i : Fin p, ∏ j : Fin N,
        ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin N) (MvPolynomial (ℕ × ℕ) ℤ)) -
          MvPolynomial.X (Sum.inr j)) =
      ∑ μ : Set.Iic (YoungDiagram.rect p N),
        (-1 : MvPolynomial (ℕ × ℕ) ℤ) ^ (YoungDiagram.rectComplement μ).val.card •
          (MvPolynomial.rename Sum.inl (multivariateMonicPoly univMonicPoly p μ.val) *
            MvPolynomial.rename Sum.inr
              (multivariateMonicPoly univMonicPoly N
                (YoungDiagram.rectComplement μ).val.transpose)) := by
  let A := MvPolynomial (ℕ × ℕ) ℤ
  let S := MvPolynomial (Fin p ⊕ Fin N) A
  let t : Fin p → S := fun i ↦ MvPolynomial.X (Sum.inl i)
  let x : Fin N → S := fun j ↦ MvPolynomial.X (Sum.inr j)
  let M : Matrix (Fin (p + N)) (Fin p ⊕ Fin N) S := Matrix.of fun r c ↦
    match c with
    | Sum.inl i => Polynomial.aeval (t i) (univMonicPoly r)
    | Sum.inr j => Polynomial.aeval (x j) (univMonicPoly r)
  have hdet_van : (M.submatrix id finSumFinEquiv.symm).det =
      (Matrix.vandermonde (Fin.append t x)).det := by
    rw [← Matrix.det_transpose (M.submatrix id finSumFinEquiv.symm),
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (Fin.append t x)
        (fun r : Fin (p + N) ↦ (univMonicPoly r).map (algebraMap A S))
        (fun r ↦ by rw [(univMonicPoly_monic r).natDegree_map _, univMonicPoly_natDegree])
        (fun r ↦ (univMonicPoly_monic r).map _)]
    congr 1; ext k r
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Polynomial.eval_map_algebraMap, M]
    have hkf := (finSumFinEquiv.apply_symm_apply k).symm
    rcases hk : finSumFinEquiv.symm k with i | j
    · rw [hk] at hkf; subst hkf; simp [t]
    · rw [hk] at hkf; subst hkf; simp [x]
  have hlap := det_laplace_fin_sum M
  rw [hdet_van, det_vandermonde_append t x] at hlap
  have hterm (z : Fin p ↪o Fin (p + N)) :
      ((Equiv.Perm.sign (laplacePerm z) : ℤ) : S) *
          (M.submatrix z Sum.inl).det * (M.submatrix (complOrderEmb z) Sum.inr).det =
        (Matrix.vandermonde t).det * (Matrix.vandermonde x).det *
          ((-1 : S) ^ (YoungDiagram.ofOrderEmb z).card *
            (MvPolynomial.rename Sum.inl
                (multivariateMonicPoly univMonicPoly p (YoungDiagram.ofOrderEmb z)) *
              MvPolynomial.rename Sum.inr
                (multivariateMonicPoly univMonicPoly N
                  (YoungDiagram.rectComplement (ofOrderEmbIic z)).val.transpose))) := by
    have hL : (M.submatrix z Sum.inl).det = (Matrix.vandermonde t).det *
        MvPolynomial.rename Sum.inl
          (multivariateMonicPoly univMonicPoly p (YoungDiagram.ofOrderEmb z)) := by
      rw [← Matrix.det_transpose (M.submatrix z Sum.inl)]
      have hsub : Matrix.transpose (M.submatrix z Sum.inl) =
          Matrix.of fun i j : Fin p ↦ Polynomial.aeval (t i) (univMonicPoly (z j : ℕ)) := by
        ext i j; rfl
      rw [hsub, det_eval_monic_orderEmb_eq_vandermonde_mul univMonicPoly
        (fun k ↦ (univMonicPoly_natDegree k).le) t z, MvPolynomial.rename_eq_aeval]
      rfl
    have hR : (M.submatrix (complOrderEmb z) Sum.inr).det = (Matrix.vandermonde x).det *
        MvPolynomial.rename Sum.inr
          (multivariateMonicPoly univMonicPoly N
            (YoungDiagram.rectComplement (ofOrderEmbIic z)).val.transpose) := by
      rw [← Matrix.det_transpose (M.submatrix (complOrderEmb z) Sum.inr)]
      have hsub : Matrix.transpose (M.submatrix (complOrderEmb z) Sum.inr) =
          Matrix.of fun i j : Fin N ↦
            Polynomial.aeval (x i) (univMonicPoly (complOrderEmb z j : ℕ)) := by
        ext i j; rfl
      rw [hsub, det_eval_monic_orderEmb_eq_vandermonde_mul univMonicPoly
        (fun k ↦ (univMonicPoly_natDegree k).le) x (complOrderEmb z),
        ofOrderEmb_complOrderEmb z, MvPolynomial.rename_eq_aeval]
      rfl
    have hsign : ((Equiv.Perm.sign (laplacePerm z) : ℤ) : S) =
        (-1 : S) ^ (YoungDiagram.ofOrderEmb z).card := by rw [sign_laplacePerm z]; simp
    rw [hL, hR, hsign]; ring
  simp_rw [hterm] at hlap
  have hvan_ne : (Matrix.vandermonde t).det * (Matrix.vandermonde x).det ≠ 0 :=
    mul_ne_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
        Sum.inl_injective (MvPolynomial.X_injective h))
      (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
        Sum.inr_injective (MvPolynomial.X_injective h))
  rw [← Finset.mul_sum] at hlap
  have hcancel :
      (-1 : S) ^ (p * N) * ∏ i : Fin p, ∏ j : Fin N, (t i - x j) =
        ∑ z : Fin p ↪o Fin (p + N),
          (-1 : S) ^ (YoungDiagram.ofOrderEmb z).card *
            (MvPolynomial.rename Sum.inl
                (multivariateMonicPoly univMonicPoly p (YoungDiagram.ofOrderEmb z)) *
              MvPolynomial.rename Sum.inr
                (multivariateMonicPoly univMonicPoly N
                  (YoungDiagram.rectComplement (ofOrderEmbIic z)).val.transpose)) := by
    refine mul_left_cancel₀ hvan_ne ?_
    calc (Matrix.vandermonde t).det * (Matrix.vandermonde x).det *
            ((-1 : S) ^ (p * N) * ∏ i : Fin p, ∏ j : Fin N, (t i - x j))
        = (-1 : S) ^ (p * N) * (Matrix.vandermonde t).det * (Matrix.vandermonde x).det *
            ∏ i : Fin p, ∏ j : Fin N, (t i - x j) := by ring
      _ = _ := hlap
  have hcancel' := congrArg ((-1 : S) ^ (p * N) * ·) hcancel
  have hsq_pN : (-1 : S) ^ (p * N) * (-1 : S) ^ (p * N) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : S) ^ 2 = 1 by ring, one_pow]
  rw [← mul_assoc, hsq_pN, one_mul, Finset.mul_sum] at hcancel'
  rw [hcancel']
  let boxEquiv : (Fin p ↪o Fin (p + N)) ≃ Set.Iic (YoungDiagram.rect p N) :=
    (YoungDiagram.orderEmbEquivBox (Nat.le_add_right p N)).trans
      (Equiv.subtypeEquivRight fun μ ↦ by
        rw [Set.mem_Iic, YoungDiagram.le_rect_iff,
          show p + N - p = N from Nat.add_sub_cancel_left p N])
  rw [← boxEquiv.symm.sum_comp]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hdiag : ofOrderEmbIic (boxEquiv.symm μ) = μ := by
    apply Subtype.ext
    have heq := congrArg Subtype.val (boxEquiv.apply_symm_apply μ)
    change (YoungDiagram.orderEmbEquivBox (Nat.le_add_right p N)
      (boxEquiv.symm μ)).val = μ.val at heq
    exact (YoungDiagram.orderEmbEquivBox_apply_coe (Nat.le_add_right p N)
      (boxEquiv.symm μ)).symm.trans heq
  have hdiag_val : YoungDiagram.ofOrderEmb (boxEquiv.symm μ) = μ.val :=
    congrArg Subtype.val hdiag
  rw [hdiag, hdiag_val]
  have hcard : μ.val.card + (YoungDiagram.rectComplement μ).val.card = p * N := by
    rw [add_comm]
    exact YoungDiagram.card_rectComplement_add_card μ
  have hpow : (-1 : S) ^ (p * N) * (-1 : S) ^ μ.val.card =
      (-1 : S) ^ (YoungDiagram.rectComplement μ).val.card := by
    calc (-1 : S) ^ (p * N) * (-1 : S) ^ μ.val.card
        = (-1 : S) ^ ((YoungDiagram.rectComplement μ).val.card + μ.val.card) *
            (-1 : S) ^ μ.val.card := by rw [← hcard, add_comm]
      _ = (-1 : S) ^ (YoungDiagram.rectComplement μ).val.card *
            ((-1 : S) ^ μ.val.card * (-1 : S) ^ μ.val.card) := by rw [pow_add, mul_assoc]
      _ = (-1 : S) ^ (YoungDiagram.rectComplement μ).val.card := by
            rw [← pow_add, ← two_mul, pow_mul, show (-1 : S) ^ 2 = 1 by ring, one_pow, mul_one]
  rw [← mul_assoc, hpow, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]

/-- **Generalized dual Cauchy identity**: for any commutative ring `R`, `p N : ℕ`, and any monic
polynomial family `φ : ℕ → R[X]` with `(φ k).Monic` and `(φ k).natDegree = k`,
\[
  \prod_{i < p} \prod_{j < N} (t_i - x_j)
  = \sum_{\mu \subseteq (N^p)} (-1)^{|\mu^c|}
    \Phi_\mu(t_0, \dots, t_{p-1}) \, \Phi_{(\mu^c)^t}(x_0, \dots, x_{N-1})
\]
in `MvPolynomial (Fin p ⊕ Fin N) R`, where $\mu^c$ is `YoungDiagram.rectComplement μ` in
$p \times N$ and $(\mu^c)^t = (\mu^t)^c$. -/
theorem multivariateMonicPoly_dual_cauchy {R : Type*} [CommRing R] (p N : ℕ) (φ : ℕ → R[X])
    (hφ : ∀ k, (φ k).Monic ∧ (φ k).natDegree = k) :
    ∏ i : Fin p, ∏ j : Fin N,
        ((X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin N) R) - X (Sum.inr j)) =
      ∑ μ : Set.Iic (YoungDiagram.rect p N),
        (-1 : R) ^ (YoungDiagram.rectComplement μ).val.card •
          (rename Sum.inl (multivariateMonicPoly φ p μ.val) *
            rename Sum.inr
              (multivariateMonicPoly φ N (YoungDiagram.rectComplement μ).val.transpose)) := by
  let ψ : MvPolynomial (ℕ × ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun q : ℕ × ℕ ↦ (φ q.1).coeff q.2)
  have hmap_poly (m : ℕ) : (univMonicPoly m).map ψ = φ m := by
    ext r
    rw [Polynomial.coeff_map, univMonicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, zero_add, sum_eq_single r]
      · simp [ψ]
      · intro k _ hkr; simp [hkr.symm]
      · exact fun hnot ↦ absurd (mem_range.mpr hlt) hnot
    · rw [ite_eq_left rfl, sum_eq_zero fun k hk ↦ by simp [(mem_range.mp hk).ne'],
        add_zero, map_one]
      have h := (hφ r).1.leadingCoeff.symm
      rwa [Polynomial.leadingCoeff, (hφ r).2] at h
    · rw [ite_eq_right hgt.ne', zero_add, sum_eq_zero fun k hk ↦ by
        simp [((mem_range.mp hk).trans hgt).ne'], map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt ((hφ m).2.le.trans_lt hgt)).symm
  have h := congrArg (MvPolynomial.map ψ) (multivariateMonicPoly_dual_cauchy_univ p N)
  simp only [map_prod, map_sub, MvPolynomial.map_X, map_sum, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one] at h
  refine h.trans (sum_congr rfl fun μ _ ↦ ?_)
  rw [MvPolynomial.map_rename ψ, MvPolynomial.map_rename ψ,
    map_multivariateMonicPoly, map_multivariateMonicPoly, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  simp_rw [hmap_poly]

/-- Evaluated generalized dual Cauchy identity for arbitrary families `t : Fin p → S` and
`x : Fin N → S` in any commutative `R`-algebra `S`. -/
theorem aeval_multivariateMonicPoly_dual_cauchy {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p N : ℕ) (φ : ℕ → R[X]) (hφ : ∀ k, (φ k).Monic ∧ (φ k).natDegree = k)
    (t : Fin p → S) (x : Fin N → S) :
    ∏ i : Fin p, ∏ j : Fin N, (t i - x j) =
      ∑ μ : Set.Iic (YoungDiagram.rect p N),
        (-1 : S) ^ (YoungDiagram.rectComplement μ).val.card *
          (MvPolynomial.aeval t (multivariateMonicPoly φ p μ.val) *
            MvPolynomial.aeval x
              (multivariateMonicPoly φ N (YoungDiagram.rectComplement μ).val.transpose)) := by
  have h := congrArg (MvPolynomial.aeval (Sum.elim t x))
    (multivariateMonicPoly_dual_cauchy p N φ hφ)
  simp only [map_prod, map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, map_sum,
    map_mul, MvPolynomial.aeval_rename, Function.comp_def, Algebra.smul_def, map_pow, map_neg,
    map_one] at h
  simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one] using h

/-- Schur polynomial specialization of the box-complement dual Cauchy identity. -/
theorem diagramSchurPoly_dual_cauchy {R : Type*} [CommRing R] (p N : ℕ) :
    ∏ i : Fin p, ∏ j : Fin N,
        ((X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin N) R) - X (Sum.inr j)) =
      ∑ μ : Set.Iic (YoungDiagram.rect p N),
        (-1 : R) ^ (YoungDiagram.rectComplement μ).val.card •
          (rename Sum.inl (diagramSchurPoly p R μ.val) *
            rename Sum.inr
              (diagramSchurPoly N R (YoungDiagram.rectComplement μ).val.transpose)) := by
  have hz := congrArg (MvPolynomial.map (Int.castRingHom R))
    (multivariateMonicPoly_dual_cauchy p N (fun k ↦ (Polynomial.X : ℤ[X]) ^ k)
      (fun k ↦ ⟨Polynomial.monic_X_pow k, Polynomial.natDegree_X_pow k⟩))
  simp only [map_prod, map_sub, MvPolynomial.map_X, map_sum, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one,
    multivariateMonicPoly_X_pow] at hz
  refine hz.trans (sum_congr rfl fun μ _ ↦ ?_)
  rw [MvPolynomial.map_rename (Int.castRingHom R), MvPolynomial.map_rename (Int.castRingHom R),
    map_diagramSchurPoly, map_diagramSchurPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_pow, map_neg, map_one]

end DualCauchy

end MvPolynomial
