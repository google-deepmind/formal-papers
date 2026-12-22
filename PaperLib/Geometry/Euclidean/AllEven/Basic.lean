module

public import PaperLib.Geometry.Euclidean.AllEven.Defs

/-!
# Structural Theorems, Parity Obstructions, and Dimension Monotonicity for All-Even Sets

Structural theorems, cardinality parity, planar equivalence, isometric embeddings, central-symmetry
and coplanarity obstructions, and dimension monotonicity for all-even and line-all-even finite
point sets in Euclidean spaces:

* **Cardinality parity**: `EuclideanGeometry.exists_planeProjectionCount_eq_card`,
  `EuclideanGeometry.IsAllEven.even_card`, `EuclideanGeometry.exists_notMem_secantDirections`,
  and `EuclideanGeometry.IsLineAllEven.even_card` ($|S|$ is even in dimensions $d \ge 1$).
* **Planar equivalence and embeddings**:
  `EuclideanGeometry.planeProjectionCount_finTwo_eq_lineProjectionCount`,
  `EuclideanGeometry.lineProjectionCount_finTwo_eq_planeProjectionCount`,
  `EuclideanGeometry.isAllEven_finTwo_iff_isLineAllEven`, and
  `EuclideanGeometry.isLineAllEven_embedFinTwo_of_isAllEven` (every planar all-even set embeds
  as a line-all-even set in $\mathbb{R}^d$ for $d \ge 2$).
* **Three-dimensional structural theorems and central symmetry**:
  `EuclideanGeometry.exists_planeProjectionCount_eq_one_of_coplanar`,
  `EuclideanGeometry.exists_odd_planeProjectionCount_of_coplanar`,
  `EuclideanGeometry.IsAllEven.affineSpan_eq_top`,
  `EuclideanGeometry.exists_odd_planeProjectionCount_of_centralSymm`,
  `EuclideanGeometry.not_isAllEven_of_centralSymm`,
  `EuclideanGeometry.exists_odd_planeProjectionCount_of_odd_lineProjectionCount`, and
  `EuclideanGeometry.IsAllEven.isLineAllEven`.
* **Dimension monotonicity**: `EuclideanGeometry.exists_odd_planeProjectionCount_higher` ($d \ge 1$)
  and `EuclideanGeometry.exists_odd_lineProjectionCount_higher` ($d \ge 2$).

## References

* Daniel Kalmanovich, Gabriel Nivasch, *All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*,
  arXiv:2610.38864 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Kernel-Equivalence Cardinality and Moment-Curve Polynomial Helpers -/

/-- Two maps with identical kernel equivalence on a set `s` produce images of equal
cardinality `ncard`. -/
theorem ncard_image_eq_of_kernel_eq {α β γ : Type*} {s : Set α}
    {f : α → β} {g : α → γ} (hfg : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (f '' s).ncard = (g '' s).ncard := by
  classical
  let φ : (f '' s) → (g '' s) := fun y ↦
    ⟨g (Classical.choose y.property), ⟨Classical.choose y.property,
        (Classical.choose_spec y.property).1, rfl⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
    have hx₁ := Classical.choose_spec hy₁
    have hx₂ := Classical.choose_spec hy₂
    have hg : g (Classical.choose hy₁) = g (Classical.choose hy₂) := congrArg Subtype.val h
    have hf : f (Classical.choose hy₁) = f (Classical.choose hy₂) :=
      (hfg _ hx₁.1 _ hx₂.1).mpr hg
    exact Subtype.ext (hx₁.2.symm.trans (hf.trans hx₂.2))
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, x, hx, rfl⟩
    refine ⟨⟨f x, x, hx, rfl⟩, Subtype.ext ?_⟩
    have hx' := Classical.choose_spec (⟨x, hx, rfl⟩ : f x ∈ f '' s)
    exact (hfg _ hx'.1 _ hx).mp hx'.2
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

private noncomputable def momentVec (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ t ^ (i : ℕ)

@[simp]
private theorem momentVec_apply (d : ℕ) (t : ℝ) (i : Fin d) :
    momentVec d t i = t ^ (i : ℕ) :=
  rfl

private theorem momentVec_ne_zero {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    momentVec d t ≠ 0 := by
  intro h
  have h0 : momentVec d t ⟨0, hd⟩ = 0 := congrArg (· ⟨0, hd⟩) h
  simp at h0

private theorem finset_sum_C_mul_X_pow_ne_zero {m : ℕ} (c : Fin m → ℝ)
    (hc : ∃ i₀ : Fin m, c i₀ ≠ 0) :
    (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) ≠ 0 := by
  rcases hc with ⟨i₀, hi₀⟩
  intro hp
  have hcoeff : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff (i₀ : ℕ) = 0 := by
    rw [hp, Polynomial.coeff_zero]
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · exact hi₀ (by simpa using hcoeff)
  · intro i _ hi
    have hval : (i₀ : ℕ) ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
    simp [hval]
  · intro hi0
    exact absurd (Finset.mem_univ i₀) hi0

private theorem exists_momentVec_notMem_of_finite_submodules {d : ℕ}
    (F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin d)))) (hF : ∀ W ∈ F, W ≠ ⊤) :
    ∃ t : ℝ, ∀ W ∈ F, momentVec d t ∉ W := by
  classical
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, fun W hW _ ↦ hF W hW ?_⟩
    ext x
    simp [Subsingleton.elim x 0]
  · have hex_orth : ∀ W ∈ F, ∃ n ∈ Wᗮ, n ≠ 0 := by
      intro W hW
      have hne_bot : Wᗮ ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        rw [hbot, finrank_bot, add_zero] at hsum
        exact hF W hW (Submodule.eq_top_of_finrank_eq hsum)
      exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    choose n hn_mem hn_ne using hex_orth
    let poly : ∀ W ∈ F, Polynomial ℝ := fun W hW ↦
      ∑ i : Fin d, Polynomial.C (n W hW i) * Polynomial.X ^ (i : ℕ)
    have hpoly_ne : ∀ W hW, poly W hW ≠ 0 := by
      intro W hW
      refine finset_sum_C_mul_X_pow_ne_zero (fun i ↦ n W hW i) ?_
      by_contra hzero
      push Not at hzero
      exact hn_ne W hW (by ext i; exact hzero i)
    let badRoots : Finset ℝ := F.attach.biUnion fun W ↦ (poly W.val W.property).roots.toFinset
    obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset badRoots
    refine ⟨t, fun W hW hmem ↦ ?_⟩
    have hinner : ⟪n W hW, momentVec d t⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hmem (hn_mem W hW)
    have heval : Polynomial.eval t (poly W hW) = 0 := by
      change (Polynomial.evalRingHom t) (poly W hW) = 0
      rw [map_sum]
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
      simpa [mul_comm] using hinner
    have hroot : t ∈ (poly W hW).roots :=
      (Polynomial.mem_roots (hpoly_ne W hW)).mpr heval
    exact ht (Finset.mem_biUnion.mpr
      ⟨⟨W, hW⟩, Finset.mem_attach _ _, Multiset.mem_toFinset.mpr hroot⟩)

/-! ### Cardinality Parity of All-Even and Line-All-Even Sets -/

section Parity

/-- In dimension $d \ge 1$, there exists a projective direction whose hyperplane projection count
on $S$ equals $|S|$. -/
theorem exists_planeProjectionCount_eq_card {d : ℕ} (hd : 1 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d)), planeProjectionCount S ℓ = S.card := by
  classical
  let F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    S.offDiag.attach.image fun pq ↦ (ℝ ∙ (pq.val.2 - pq.val.1))ᗮ
  have hF : ∀ W ∈ F, W ≠ ⊤ := by
    intro W hW
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_offDiag, Prod.exists] at hW
    rcases hW with ⟨p, q, ⟨_, _, hpq⟩, rfl⟩
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have h1 : Module.finrank ℝ (ℝ ∙ (q - p)) = 1 := finrank_span_singleton hne
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (q - p))
    rw [h1, finrank_euclideanSpace_fin] at hsum
    intro htop
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hsum
    omega
  obtain ⟨t, ht⟩ := exists_momentVec_notMem_of_finite_submodules F hF
  refine ⟨Projectivization.mk ℝ (momentVec d t) (momentVec_ne_zero hd t), ?_⟩
  rw [planeProjectionCount_mk, ← Set.ncard_coe_finset S]
  refine Set.InjOn.ncard_image fun p hp q hq hpq ↦ ?_
  by_contra hne
  have hmemF : (ℝ ∙ (q - p))ᗮ ∈ F := by
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_offDiag, Prod.exists]
    exact ⟨p, q, ⟨hp, hq, hne⟩, rfl⟩
  apply ht _ hmemF
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero]
  exact hpq.symm

/-- Every all-even point set in $\mathbb{R}^d$ ($d \ge 1$) has even cardinality. -/
theorem IsAllEven.even_card {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsAllEven S) :
    Even S.card := by
  obtain ⟨ℓ, hℓ⟩ := exists_planeProjectionCount_eq_card hd S
  rw [← hℓ]
  exact (isAllEven_iff.mp hS).2 ℓ

/-- In dimension $d \ge 2$, every finite set $S \subset \mathbb{R}^d$ admits a non-secant
direction $\ell \notin \mathrm{secantDirections}(S)$. -/
theorem exists_notMem_secantDirections {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d)), ℓ ∉ secantDirections S := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd⟩ (1 : ℝ)
  have hne : ∀ t : ℝ, e₀ + t • e₁ ≠ 0 := by
    intro t ht
    have h0 : (e₀ + t • e₁) ⟨0, by omega⟩ = 0 := congrArg (· ⟨0, by omega⟩) ht
    simp [e₀, e₁] at h0
  let dir : ℝ → ℙ ℝ (EuclideanSpace ℝ (Fin d)) := fun t ↦
    Projectivization.mk ℝ (e₀ + t • e₁) (hne t)
  have hinj : Function.Injective dir := by
    intro t₁ t₂ hdir
    simp only [dir, projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hdir
    rcases hdir with ⟨c, _, hc⟩
    have h0 : (e₀ + t₁ • e₁) ⟨0, by omega⟩ = (c • (e₀ + t₂ • e₁)) ⟨0, by omega⟩ :=
      congrArg (· ⟨0, by omega⟩) hc
    have h1 : (e₀ + t₁ • e₁) ⟨1, hd⟩ = (c • (e₀ + t₂ • e₁)) ⟨1, hd⟩ :=
      congrArg (· ⟨1, hd⟩) hc
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, hd⟩ := by simp [Fin.ext_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, PiLp.single_eq_same,
      PiLp.single_eq_of_ne (p := 2) h01.symm, PiLp.single_eq_of_ne (p := 2) h01,
      mul_one] at h0 h1
    have hc1 : 1 = c := by simpa using h0
    subst hc1
    simpa using h1
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset
    ((secantDirections S).preimage dir hinj.injOn)
  exact ⟨dir t, fun hmem ↦ ht (Finset.mem_preimage.mpr hmem)⟩

/-- Every line-all-even point set in $\mathbb{R}^d$ ($d \ge 1$) has even cardinality. -/
theorem IsLineAllEven.even_card {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : IsLineAllEven S) :
    Even S.card := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨ℓ, hℓ⟩ := exists_notMem_secantDirections hd2 S
    rw [← lineProjectionCount_eq_card_of_notMem_secantDirections hℓ]
    exact (isLineAllEven_iff.mp hS).2 ℓ
  · have hd1 : d = 1 := by omega
    subst hd1
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hu : u ≠ 0 := by
      intro h
      have h0 : u 0 = 0 := congrArg (· 0) h
      simp [u] at h0
    let ℓ := Projectivization.mk ℝ u hu
    have heven := (isLineAllEven_iff.mp hS).2 ℓ
    have htop : ℓ.submodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Projectivization.finrank_submodule, finrank_euclideanSpace_fin]
    have hmkQ : ℓ.submodule.mkQ = 0 := by
      ext x
      simp [Submodule.Quotient.mk_eq_zero, htop]
    have hcount : lineProjectionCount S ℓ = 1 := by
      rw [lineProjectionCount_def, hmkQ]
      have himg : ((0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 1) ⧸ ℓ.submodule) '' (S : Set _)) = {0} := by
        ext y
        simp only [Set.mem_image, LinearMap.zero_apply, SetLike.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦
          let ⟨p, hp⟩ := hS.nonempty
          ⟨p, hp, h.symm⟩⟩
      rw [himg, Set.ncard_singleton]
    rw [hcount] at heven
    exact absurd heven (by decide)

end Parity

/-! ### Planar Equivalence and Isometric Embedding into Higher Dimensions -/

section Planar

private noncomputable def perpFinTwo (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]

@[simp]
private theorem perpFinTwo_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    perpFinTwo u 0 = -u 1 :=
  rfl

@[simp]
private theorem perpFinTwo_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    perpFinTwo u 1 = u 0 :=
  rfl

private theorem perpFinTwo_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    perpFinTwo u ≠ 0 := by
  intro h
  apply hu
  ext i
  fin_cases i
  · simpa using congrArg (· 1) h
  · simpa using neg_eq_zero.mp (congrArg (· 0) h)

private theorem mem_span_perpFinTwo_iff {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ ℝ ∙ perpFinTwo u ↔ ⟪w, u⟫ = 0 := by
  rw [Submodule.mem_span_singleton, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul, perpFinTwo_apply_zero, perpFinTwo_apply_one]
    ring
  · intro h
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · exfalso
        apply hu
        ext i
        fin_cases i <;> assumption
      · refine ⟨-w 0 / u 1, ?_⟩
        ext i
        fin_cases i
        · change (-w 0 / u 1) * (-u 1) = w 0
          field_simp
        · change (-w 0 / u 1) * u 0 = w 1
          rw [hu0] at h ⊢
          simp only [zero_mul, zero_add, mul_zero] at h ⊢
          exact (mul_eq_zero.mp h).resolve_left hu1 |>.symm
    · refine ⟨w 1 / u 0, ?_⟩
      ext i
      fin_cases i
      · change (w 1 / u 0) * (-u 1) = w 0
        field_simp
        linarith
      · change (w 1 / u 0) * u 0 = w 1
        field_simp

private theorem mkQ_perpFinTwo_eq_iff {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (ℝ ∙ perpFinTwo u).mkQ p = (ℝ ∙ perpFinTwo u).mkQ q ↔ ⟪p, u⟫ = ⟪q, u⟫ := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
    mem_span_perpFinTwo_iff hu, inner_sub_left, sub_eq_zero]

/-- In $\mathbb{R}^2$, every hyperplane projection count equals the line projection count in the
orthogonal direction. -/
theorem planeProjectionCount_finTwo_eq_lineProjectionCount
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      planeProjectionCount S ℓ = lineProjectionCount S ℓ' := by
  induction ℓ using Projectivization.ind with
  | h u hu =>
    refine ⟨Projectivization.mk ℝ (perpFinTwo u) (perpFinTwo_ne_zero hu), ?_⟩
    rw [planeProjectionCount_mk, lineProjectionCount_mk]
    exact ncard_image_eq_of_kernel_eq fun p _ q _ ↦ (mkQ_perpFinTwo_eq_iff hu p q).symm

/-- In $\mathbb{R}^2$, every line projection count equals the hyperplane projection count in the
orthogonal direction. -/
theorem lineProjectionCount_finTwo_eq_planeProjectionCount
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      lineProjectionCount S ℓ' = planeProjectionCount S ℓ := by
  induction ℓ' using Projectivization.ind with
  | h v hv =>
    let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 1, -v 0]
    have hu : u ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · simpa [u] using neg_eq_zero.mp (congrArg (· 1) h)
      · simpa [u] using congrArg (· 0) h
    have huv : perpFinTwo u = v := by
      ext i
      fin_cases i <;> simp [u]
    refine ⟨Projectivization.mk ℝ u hu, ?_⟩
    rw [planeProjectionCount_mk, lineProjectionCount_mk, ← huv]
    exact ncard_image_eq_of_kernel_eq fun p _ q _ ↦ mkQ_perpFinTwo_eq_iff hu p q

/-- For finite planar point sets $S \subset \mathbb{R}^2$, being all-even is equivalent to being
line-all-even. -/
theorem isAllEven_finTwo_iff_isLineAllEven (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAllEven S ↔ IsLineAllEven S := by
  rw [isAllEven_iff, isLineAllEven_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ℓ' ↦ ?_, fun h ℓ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := lineProjectionCount_finTwo_eq_planeProjectionCount S ℓ'
    rw [hℓ]
    exact h ℓ
  · obtain ⟨ℓ', hℓ'⟩ := planeProjectionCount_finTwo_eq_lineProjectionCount S ℓ
    rw [hℓ']
    exact h ℓ'

/-- Any planar all-even set $A \subset \mathbb{R}^2$ embeds via `embedFinTwo` as a line-all-even
set in $\mathbb{R}^d$ for every $d \ge 2$. -/
theorem isLineAllEven_embedFinTwo_of_isAllEven {d : ℕ} (hd : 2 ≤ d)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : IsAllEven A) :
    IsLineAllEven (A.map ⟨embedFinTwo hd, (embedFinTwo hd).injective⟩) := by
  rw [isLineAllEven_iff]
  refine ⟨Finset.Nonempty.map (f := ⟨embedFinTwo hd, (embedFinTwo hd).injective⟩) hA.nonempty,
    fun ℓ ↦ ?_⟩
  induction ℓ using Projectivization.ind with
  | h u hu =>
    let v : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u ⟨0, by omega⟩, u ⟨1, hd⟩]
    by_cases huv : ∃ hv : v ≠ 0, embedFinTwo hd v = u
    · rcases huv with ⟨hv, huv⟩
      have hlineA := (isLineAllEven_iff.mp ((isAllEven_finTwo_iff_isLineAllEven A).mp hA)).2
        (Projectivization.mk ℝ v hv)
      convert hlineA using 1
      rw [lineProjectionCount_mk, lineProjectionCount_mk, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.image_image]
      refine ncard_image_eq_of_kernel_eq fun a₁ _ a₂ _ ↦ ?_
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ, ← huv, ← map_sub,
        Submodule.mem_span_singleton]
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, (embedFinTwo hd).injective (by simpa [map_smul] using hc)⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [← map_smul, hc]⟩
    · have hinj : Set.InjOn (fun a ↦ (ℝ ∙ u).mkQ (embedFinTwo hd a))
          (A : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro a₁ _ a₂ _ ha
        rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ, ← map_sub,
          Submodule.mem_span_singleton] at ha
        rcases ha with ⟨c, hc⟩
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc
          exact sub_eq_zero.mp ((embedFinTwo hd).injective (by simpa using hc.symm))
        · exfalso
          apply huv
          have hu_eq : u = embedFinTwo hd (c⁻¹ • (a₁ - a₂)) := by
            rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          have hv_eq : v = c⁻¹ • (a₁ - a₂) := by
            have h0 : u ⟨0, by omega⟩ = (c⁻¹ • (a₁ - a₂)) 0 :=
              (congrArg (· ⟨0, by omega⟩) hu_eq).trans (embedFinTwo_apply_zero hd _)
            have h1 : u ⟨1, hd⟩ = (c⁻¹ • (a₁ - a₂)) 1 :=
              (congrArg (· ⟨1, hd⟩) hu_eq).trans (embedFinTwo_apply_one hd _)
            ext i
            fin_cases i
            · simpa [v] using h0
            · simpa [v] using h1
          refine ⟨fun hv0 ↦ hu ?_, hv_eq ▸ hu_eq.symm⟩
          rw [hu_eq, ← hv_eq, hv0, map_zero]
      have hcount :
          lineProjectionCount (A.map ⟨embedFinTwo hd, (embedFinTwo hd).injective⟩)
            (Projectivization.mk ℝ u hu) = A.card := by
        rw [lineProjectionCount_mk, Finset.coe_map, Function.Embedding.coeFn_mk, Set.image_image,
          hinj.ncard_image, Set.ncard_coe_finset]
      rw [hcount]
      exact IsAllEven.even_card (by omega) hA

end Planar

/-! ### Three-Dimensional Structural Theorems and Central Symmetry -/

section Structural3D

/-- Every nonempty coplanar finite set $S \subset \mathbb{R}^3$ admits a direction whose
hyperplane projection count equals $1$. -/
theorem exists_planeProjectionCount_eq_one_of_coplanar
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : S.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), planeProjectionCount S ℓ = 1 := by
  let W := vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hW_dim : Module.finrank ℝ W ≤ 2 := hdim
  have hne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hsum
    omega
  obtain ⟨u, hu_mem, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨p₀, hp₀⟩ := hS
  refine ⟨Projectivization.mk ℝ u hu, ?_⟩
  rw [planeProjectionCount_mk]
  have himg : ((fun p ↦ ⟪p, u⟫) '' (S : Set (EuclideanSpace ℝ (Fin 3)))) = {⟪p₀, u⟫} := by
    ext r
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hsub : p - p₀ ∈ W := vsub_mem_vectorSpan ℝ hp hp₀
      have hinner : ⟪p - p₀, u⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hsub hu_mem
      rw [inner_sub_left, sub_eq_zero] at hinner
      exact hinner
    · rintro rfl
      exact ⟨p₀, hp₀, rfl⟩
  rw [himg, Set.ncard_singleton]

/-- Every nonempty coplanar finite set $S \subset \mathbb{R}^3$ admits an odd hyperplane
direction. -/
theorem exists_odd_planeProjectionCount_of_coplanar
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : S.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (planeProjectionCount S ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := exists_planeProjectionCount_eq_one_of_coplanar hS hdim
  exact ⟨ℓ, hℓ ▸ odd_one⟩

/-- Every all-even point set in $\mathbb{R}^3$ affinely spans $\mathbb{R}^3$. -/
theorem IsAllEven.affineSpan_eq_top {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : IsAllEven S) :
    affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
  by_contra hneq
  have hdir_ne : (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))).direction ≠ ⊤ := by
    intro htop
    exact hneq ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (hS.nonempty.to_set.affineSpan ℝ)).mp htop)
  rw [direction_affineSpan] at hdir_ne
  have hlt : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := lt_top_iff_ne_top.mpr hdir_ne
  have hfin : Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) < 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨ℓ, hodd⟩ := exists_odd_planeProjectionCount_of_coplanar hS.nonempty (by omega)
  exact (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hS).2 ℓ)) hodd

private theorem odd_card_of_invol_unique_fix {α : Type*} (T : Finset α)
    (σ : α → α) (hσ_invol : ∀ x, σ (σ x) = x) (hσ_mem : ∀ x ∈ T, σ x ∈ T)
    (α₀ : α) (hα₀ : α₀ ∈ T) (hσ_fix : ∀ x, σ x = x ↔ x = α₀) :
    Odd T.card := by
  classical
  have hα₀_fix : σ α₀ = α₀ := (hσ_fix α₀).mpr rfl
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hT : T = {α₀}
    · rw [hT, Finset.card_singleton]
      exact odd_one
    · have hex : ∃ x ∈ T, x ≠ α₀ := by
        by_contra h
        push Not at h
        apply hT
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun hy ↦ h y hy, fun hy ↦ hy ▸ hα₀⟩
      rcases hex with ⟨x, hx, hx_ne⟩
      have hσx_ne_x : σ x ≠ x := fun h ↦ hx_ne ((hσ_fix x).mp h)
      have hσx_ne_α₀ : σ x ≠ α₀ := fun h ↦
        hx_ne (by simpa [hσ_invol x, hα₀_fix] using congrArg σ h)
      let T' := (T.erase x).erase (σ x)
      have hT'_ssub : T' ⊂ T :=
        (Finset.erase_ssubset (Finset.mem_erase.mpr ⟨hσx_ne_x, hσ_mem x hx⟩)).trans
          (Finset.erase_ssubset hx)
      have hT'_mem : ∀ y ∈ T', σ y ∈ T' := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        refine ⟨fun h ↦ hy.2.1 (by simpa [hσ_invol y, hσ_invol x] using congrArg σ h),
          fun h ↦ hy.1 (by simpa [hσ_invol y] using congrArg σ h),
          hσ_mem y hy.2.2⟩
      have hα₀' : α₀ ∈ T' := by
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hσx_ne_α₀.symm, hx_ne.symm, hα₀⟩
      have hcard : T.card = T'.card + 2 := by
        have h1 : T'.card + 1 = (T.erase x).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hσx_ne_x, hσ_mem x hx⟩)
        have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        omega
      rw [hcard]
      exact (ih T' hT'_ssub hT'_mem hα₀').add_even even_two

/-- Every nonempty centrally symmetric finite point set $S \subset \mathbb{R}^d$ ($d \ge 2$)
admits an odd hyperplane direction. -/
theorem exists_odd_planeProjectionCount_of_centralSymm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    (hc : ∃ c : EuclideanSpace ℝ (Fin d), ∀ p ∈ S, (2 • c - p) ∈ S) :
    ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d)), Odd (planeProjectionCount S ℓ) := by
  classical
  rcases hc with ⟨c, hc⟩
  obtain ⟨p₀, hp₀⟩ := hS
  have hex_u : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ⟪p₀ - c, u⟫ = 0 := by
    by_cases hpc : p₀ = c
    · refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ ?_, ?_⟩
      · have h0 := congrArg (· ⟨0, by omega⟩) h
        simp at h0
      · simp [hpc]
    · have hne : p₀ - c ≠ 0 := sub_ne_zero.mpr hpc
      have hne_bot : (ℝ ∙ (p₀ - c))ᗮ ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p₀ - c))
        rw [hbot, finrank_bot, add_zero, finrank_span_singleton hne,
          finrank_euclideanSpace_fin] at hsum
        omega
      obtain ⟨u, hu_mem, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨u, hu,
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) hu_mem⟩
  rcases hex_u with ⟨u, hu, hpu⟩
  let T : Finset ℝ := S.image fun p ↦ ⟪p, u⟫
  let α₀ : ℝ := ⟪c, u⟫
  let σ : ℝ → ℝ := fun x ↦ 2 * α₀ - x
  have hα₀_eq : ⟪p₀, u⟫ = α₀ := by
    rw [inner_sub_left, sub_eq_zero] at hpu
    exact hpu
  have hα₀_mem : α₀ ∈ T := Finset.mem_image.mpr ⟨p₀, hp₀, hα₀_eq⟩
  have hσ_mem : ∀ x ∈ T, σ x ∈ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    refine Finset.mem_image.mpr ⟨2 • c - p, hc p hp, ?_⟩
    rw [two_smul, inner_sub_left, inner_add_left]
    simp [σ, α₀]
    ring
  have hodd : Odd T.card :=
    odd_card_of_invol_unique_fix T σ (fun x ↦ by ring) hσ_mem α₀ hα₀_mem
      (fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  refine ⟨Projectivization.mk ℝ u hu, ?_⟩
  rw [planeProjectionCount_mk]
  have hcoe : ((fun p ↦ ⟪p, u⟫) '' (S : Set (EuclideanSpace ℝ (Fin d)))) = (T : Set ℝ) := by
    simp [T]
  rwa [hcoe, Set.ncard_coe_finset]

/-- No nonempty centrally symmetric finite point set in $\mathbb{R}^d$ ($d \ge 2$) is all-even. -/
theorem not_isAllEven_of_centralSymm {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty)
    (hc : ∃ c : EuclideanSpace ℝ (Fin d), ∀ p ∈ S, (2 • c - p) ∈ S) :
    ¬ IsAllEven S := by
  intro hAE
  obtain ⟨ℓ, hodd⟩ := exists_odd_planeProjectionCount_of_centralSymm hd hS hc
  exact (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hAE).2 ℓ)) hodd

/-- In dimension $d \ge 2$, any finite point set admitting an odd line direction also admits an
odd hyperplane direction. -/
theorem exists_odd_planeProjectionCount_of_odd_lineProjectionCount_two_le
    {d : ℕ} (hd : 2 ≤ d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin d)), Odd (lineProjectionCount S ℓ)) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin d)), Odd (planeProjectionCount S ℓ') := by
  classical
  rcases h with ⟨ℓ, hodd⟩
  have hsum := Submodule.finrank_add_finrank_orthogonal ℓ.submodule
  rw [Projectivization.finrank_submodule, finrank_euclideanSpace_fin] at hsum
  set m := Module.finrank ℝ ℓ.submoduleᗮ
  have hm : 1 ≤ m := by omega
  let b : Module.Basis (Fin m) ℝ ℓ.submoduleᗮ := Module.finBasisOfFinrankEq ℝ ℓ.submoduleᗮ rfl
  let u : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    ∑ i : Fin m, t ^ (i : ℕ) • (b i : EuclideanSpace ℝ (Fin d))
  have hu_orth : ∀ t : ℝ, u t ∈ ℓ.submoduleᗮ := fun t ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).property
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := by
    intro t ht
    have hsub : (∑ i : Fin m, t ^ (i : ℕ) • b i) = 0 := by
      ext j
      simpa [u] using congrArg (· j) ht
    have h0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i ↦ t ^ (i : ℕ)) hsub
      ⟨0, hm⟩
    simp at h0
  let badPairs := (S ×ˢ S).filter fun pq ↦ ℓ.submodule.mkQ pq.1 ≠ ℓ.submodule.mkQ pq.2
  have hex_i : ∀ pq ∈ badPairs, ∃ i : Fin m,
      ⟪pq.2 - pq.1, (b i : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
    intro pq hpq
    have hne : ℓ.submodule.mkQ pq.1 ≠ ℓ.submodule.mkQ pq.2 := (Finset.mem_filter.mp hpq).2
    by_contra hzero
    push Not at hzero
    have horth : pq.2 - pq.1 ∈ (ℓ.submoduleᗮ)ᗮ := by
      intro w hw
      have hw_val : w = ∑ i : Fin m, b.repr ⟨w, hw⟩ i • (b i : EuclideanSpace ℝ (Fin d)) := by
        have h1 : (⟨w, hw⟩ : ℓ.submoduleᗮ) = ∑ i : Fin m, b.repr ⟨w, hw⟩ i • b i :=
          (b.sum_repr ⟨w, hw⟩).symm
        have h2 := congrArg Subtype.val h1
        simp only [Submodule.coe_sum, SetLike.val_smul] at h2
        exact h2
      rw [hw_val, sum_inner]
      simp only [real_inner_smul_left]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_comm, hzero i, mul_zero]
    rw [Submodule.orthogonal_orthogonal] at horth
    apply hne
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact horth
  choose idx hidx using hex_i
  let poly : ∀ pq ∈ badPairs, Polynomial ℝ := fun pq _ ↦
    ∑ i : Fin m, Polynomial.C ⟪pq.2 - pq.1, (b i : EuclideanSpace ℝ (Fin d))⟫ *
      Polynomial.X ^ (i : ℕ)
  have hpoly_ne : ∀ pq hpq, poly pq hpq ≠ 0 := fun pq hpq ↦
    finset_sum_C_mul_X_pow_ne_zero
      (fun i ↦ ⟪pq.2 - pq.1, (b i : EuclideanSpace ℝ (Fin d))⟫) ⟨idx pq hpq, hidx pq hpq⟩
  let badRoots : Finset ℝ :=
      badPairs.attach.biUnion fun pq ↦ (poly pq.val pq.property).roots.toFinset
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finset badRoots
  refine ⟨Projectivization.mk ℝ (u t) (hu_ne t), ?_⟩
  rw [planeProjectionCount_mk]
  rw [lineProjectionCount_def] at hodd
  have hker : ∀ p ∈ S, ∀ q ∈ S, ⟪p, u t⟫ = ⟪q, u t⟫ ↔ ℓ.submodule.mkQ p = ℓ.submodule.mkQ q := by
    intro p hp q hq
    constructor
    · intro hpq
      by_contra hne
      have hmem : (p, q) ∈ badPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
      have heval : Polynomial.eval t (poly (p, q) hmem) = 0 := by
        change (Polynomial.evalRingHom t) (poly (p, q) hmem) = 0
        rw [map_sum]
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        have hsub : ⟪q - p, u t⟫ = 0 := by
          rw [inner_sub_left, sub_eq_zero]
          exact hpq.symm
        simpa [u, inner_sum, real_inner_smul_right, mul_comm] using hsub
      have hroot : t ∈ (poly (p, q) hmem).roots :=
        (Polynomial.mem_roots (hpoly_ne (p, q) hmem)).mpr heval
      exact ht (Finset.mem_biUnion.mpr
        ⟨⟨(p, q), hmem⟩, Finset.mem_attach _ _, Multiset.mem_toFinset.mpr hroot⟩)
    · intro hpq
      rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hpq
      have h0 : ⟪q - p, u t⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hpq (hu_orth t)
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0.symm
  rwa [ncard_image_eq_of_kernel_eq hker]

/-- If a finite set $S \subset \mathbb{R}^3$ has an odd line direction, then it has an odd
hyperplane direction. -/
theorem exists_odd_planeProjectionCount_of_odd_lineProjectionCount
    {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (h : ∃ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (lineProjectionCount S ℓ)) :
    ∃ ℓ' : ℙ ℝ (EuclideanSpace ℝ (Fin 3)), Odd (planeProjectionCount S ℓ') :=
  exists_odd_planeProjectionCount_of_odd_lineProjectionCount_two_le (by omega) h

/-- Every all-even point set in $\mathbb{R}^3$ is line-all-even. -/
theorem IsAllEven.isLineAllEven {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : IsAllEven S) :
    IsLineAllEven S := by
  rw [isLineAllEven_iff]
  refine ⟨hS.nonempty, fun ℓ ↦ ?_⟩
  by_contra heven
  obtain ⟨ℓ', hodd⟩ := exists_odd_planeProjectionCount_of_odd_lineProjectionCount
    ⟨ℓ, Nat.not_even_iff_odd.mp heven⟩
  exact (Nat.not_odd_iff_even.mpr ((isAllEven_iff.mp hS).2 ℓ')) hodd

end Structural3D

/-! ### Dimension Monotonicity -/

section DimensionMonotonicity

/-- If every nonempty finite subset of $\mathbb{R}^d$ ($d \ge 1$) has an odd hyperplane direction,
then the same holds in $\mathbb{R}^k$ for every $k \ge d$. -/
theorem exists_odd_planeProjectionCount_higher {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k)
    (h_all : ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
      T.Nonempty → ∃ ℓ, Odd (planeProjectionCount T ℓ))
    {S : Finset (EuclideanSpace ℝ (Fin k))} (hS : S.Nonempty) :
    ∃ ℓ, Odd (planeProjectionCount S ℓ) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  let π : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm fun i ↦ x (Fin.castLE hdk i)
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }
  let T : Finset (EuclideanSpace ℝ (Fin (m + 1))) := S.image π
  obtain ⟨ℓ₀, hodd⟩ := h_all T (hS.image π)
  induction ℓ₀ using Projectivization.ind with
  | h u hu =>
    let v : EuclideanSpace ℝ (Fin k) :=
      ∑ i : Fin (m + 1), u i • EuclideanSpace.single (Fin.castLE hdk i) (1 : ℝ)
    have hv : v ≠ 0 := by
      intro hv0
      apply hu
      ext i
      have hi : (∑ j : Fin (m + 1),
          (u j • EuclideanSpace.single (Fin.castLE hdk j) (1 : ℝ)) (Fin.castLE hdk i)) = 0 := by
        have hv' := congrArg (fun x ↦ (EuclideanSpace.equiv (Fin k) ℝ x) (Fin.castLE hdk i)) hv0
        dsimp only [v] at hv'
        rw [map_sum, Finset.sum_apply] at hv'
        simpa using hv'
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero] at hi
      have hsum : (∑ j : Fin (m + 1), if Fin.castLE hdk i = Fin.castLE hdk j then u j else 0) =
          u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : Fin.castLE hdk i ≠ Fin.castLE hdk j :=
            fun h ↦ hj (Fin.castLE_injective hdk h).symm
          simp [hne]
        · intro hi_mem
          exact absurd (Finset.mem_univ i) hi_mem
      exact hsum ▸ hi
    refine ⟨Projectivization.mk ℝ v hv, ?_⟩
    convert hodd using 1
    rw [planeProjectionCount_mk, planeProjectionCount_mk]
    have himg : ((fun p ↦ ⟪p, v⟫) '' (S : Set (EuclideanSpace ℝ (Fin k)))) =
        ((fun y ↦ ⟪y, u⟫) '' (T : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
      have hinner : ∀ p : EuclideanSpace ℝ (Fin k), ⟪p, v⟫ = ⟪π p, u⟫ := by
        intro p
        rw [real_inner_comm]
        simp only [v, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [π]
      ext r
      simp only [T, Finset.coe_image, Set.mem_image, SetLike.mem_coe, hinner]
      exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨π p, ⟨p, hp, rfl⟩, h⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, h⟩ ↦ ⟨p, hp, h⟩⟩
    rw [himg]

private noncomputable def stepProj (m : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := (EuclideanSpace.equiv (Fin m) ℝ).symm fun j ↦ x j.succ - t * x j.castSucc
  map_add' x y := by
    ext j
    change (x + y) j.succ - t * (x + y) j.castSucc =
      (x j.succ - t * x j.castSucc) + (y j.succ - t * y j.castSucc)
    simp only [PiLp.add_apply]
    ring
  map_smul' c x := by
    ext j
    change (c • x) j.succ - t * (c • x) j.castSucc = c * (x j.succ - t * x j.castSucc)
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

@[simp]
private theorem stepProj_apply (m : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    stepProj m t x j = x j.succ - t * x j.castSucc :=
  rfl

private theorem mem_ker_stepProj_iff (m : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x ∈ LinearMap.ker (stepProj m t) ↔ x ∈ ℝ ∙ momentVec (m + 1) t := by
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hj : ∀ j : Fin m, x j.succ = t * x j.castSucc :=
      fun j ↦ sub_eq_zero.mp (congrArg (· j) hx)
    have hpow : ∀ k : ℕ, ∀ hk : k < m + 1, x ⟨k, hk⟩ = x 0 * t ^ k := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [Fin.zero_eta]
      | succ k ih =>
        intro hk
        have hlt : k < m := Nat.lt_of_succ_lt_succ hk
        have hstep := hj ⟨k, hlt⟩
        rw [Fin.succ_mk, Fin.castSucc_mk] at hstep
        rw [hstep, ih (Nat.lt_succ_of_lt hlt), pow_succ]
        ring
    refine ⟨x 0, ?_⟩
    ext ⟨k, hk⟩
    simp [momentVec_apply, hpow k hk, mul_comm]
  · rintro ⟨c, rfl⟩
    ext j
    change (c • momentVec (m + 1) t) j.succ - t * (c • momentVec (m + 1) t) j.castSucc = 0
    simp only [PiLp.smul_apply, smul_eq_mul, momentVec_apply, Fin.val_succ, Fin.val_castSucc,
      pow_succ]
    ring

private theorem surjective_stepProj (m : ℕ) (t : ℝ) :
    Function.Surjective (stepProj m t) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hker_eq : LinearMap.ker (stepProj m t) = ℝ ∙ momentVec (m + 1) t := by
    ext x
    exact mem_ker_stepProj_iff m t x
  have hker : Module.finrank ℝ (LinearMap.ker (stepProj m t)) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton (momentVec_ne_zero (Nat.succ_pos m) t)
  have hrk := LinearMap.finrank_range_add_finrank_ker (stepProj m t)
  rw [hker, finrank_euclideanSpace_fin] at hrk
  rw [finrank_euclideanSpace_fin]
  omega

private theorem exists_generic_stepProj {m : ℕ} (hm : 2 ≤ m)
    (S : Finset (EuclideanSpace ℝ (Fin (m + 1)))) :
    ∃ π : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      Function.Surjective π ∧
      Set.InjOn π (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ q → r ≠ s →
        AreParallelVec (π q - π p) (π s - π r) → AreParallelVec (q - p) (s - r) := by
  classical
  let F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :=
    (S.offDiag ×ˢ S.offDiag).attach.image fun pqs ↦
      Submodule.span ℝ ({pqs.val.1.2 - pqs.val.1.1, pqs.val.2.2 - pqs.val.2.1} :
        Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hF : ∀ W ∈ F, W ≠ ⊤ := by
    intro W hW
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hW
    rcases hW with ⟨⟨pq, rs⟩, _, rfl⟩
    intro htop
    have hle : Module.finrank ℝ (Submodule.span ℝ ({pq.2 - pq.1, rs.2 - rs.1} :
        Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ 2 := by
      refine (finrank_span_le_card _).trans ?_
      simpa using Finset.card_le_two
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  obtain ⟨t, ht⟩ := exists_momentVec_notMem_of_finite_submodules F hF
  refine ⟨stepProj m t, surjective_stepProj m t, ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hne
    have hker : q - p ∈ LinearMap.ker (stepProj m t) := by
      rw [LinearMap.mem_ker, map_sub, hpq, sub_self]
    rw [mem_ker_stepProj_iff, Submodule.mem_span_singleton] at hker
    rcases hker with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hne (sub_eq_zero.mp hc.symm).symm
    have hmemF : Submodule.span ℝ ({q - p, q - p} : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∈ F := by
      simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_product, Finset.mem_offDiag]
      exact ⟨((p, q), (p, q)), ⟨⟨hp, hq, hne⟩, ⟨hp, hq, hne⟩⟩, rfl⟩
    apply ht _ hmemF
    have hmom : momentVec (m + 1) t = c⁻¹ • (q - p) := by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hmom]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro p hp q hq r hr s hs hpq hrs hpar
    rcases hpar with ⟨c, hc, hvec⟩
    have hker : (q - p) - c • (s - r) ∈ LinearMap.ker (stepProj m t) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_sub, map_sub, hvec, sub_self]
    rw [mem_ker_stepProj_iff, Submodule.mem_span_singleton] at hker
    rcases hker with ⟨a, ha⟩
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul, eq_comm, sub_eq_zero] at ha
      exact ⟨c, hc, ha⟩
    · have hmemF :
          Submodule.span ℝ ({q - p, s - r} : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∈ F := by
        simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_product, Finset.mem_offDiag]
        exact ⟨((p, q), (r, s)), ⟨⟨hp, hq, hpq⟩, ⟨hr, hs, hrs⟩⟩, rfl⟩
      exfalso
      apply ht _ hmemF
      have hmom : momentVec (m + 1) t = a⁻¹ • ((q - p) - c • (s - r)) := by
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [hmom]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- If every affinely spanning finite subset of $\mathbb{R}^d$ ($d \ge 2$) has an odd line
direction, then the same holds in $\mathbb{R}^k$ for every $k \ge d$. -/
theorem exists_odd_lineProjectionCount_higher {d k : ℕ} (hd : 2 ≤ d) (hdk : d ≤ k)
    (h_all : ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
      affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ →
        ∃ ℓ, Odd (lineProjectionCount T ℓ))
    {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin k))) = ⊤) :
    ∃ ℓ, Odd (lineProjectionCount S ℓ) := by
  classical
  by_cases hodd_card : Odd S.card
  · obtain ⟨ℓ, hℓ⟩ := exists_notMem_secantDirections (hd.trans hdk) S
    exact ⟨ℓ, (lineProjectionCount_eq_card_of_notMem_secantDirections hℓ).symm ▸ hodd_card⟩
  · have heven_card : Even S.card := Nat.not_odd_iff_even.mp hodd_card
    suffices hmain : ∀ n, d ≤ n → ∀ U : Finset (EuclideanSpace ℝ (Fin n)),
        affineSpan ℝ (U : Set (EuclideanSpace ℝ (Fin n))) = ⊤ → Even U.card →
          ∃ ℓ, Odd (lineProjectionCount U ℓ) from
      hmain k hdk S hS heven_card
    intro n hdn
    induction n, hdn using Nat.le_induction with
    | base =>
      intro U hU _
      exact h_all U hU
    | @succ m hdm ih =>
      intro U hU hU_even
      have hm : 2 ≤ m := hd.trans hdm
      obtain ⟨π, hπ_surj, hπ_inj, hπ_par⟩ := exists_generic_stepProj hm U
      let T : Finset (EuclideanSpace ℝ (Fin m)) := U.image π
      have hT_span : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin m))) = ⊤ := by
        have hcoe : (T : Set (EuclideanSpace ℝ (Fin m))) =
            π.toAffineMap '' (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
          simp [T]
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, rfl⟩ := hπ_surj y
        have hx : x ∈ affineSpan ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
          hU ▸ AffineSubspace.mem_top ℝ _ x
        rw [hcoe, ← AffineSubspace.map_span]
        exact AffineSubspace.mem_map_of_mem _ hx
      have hT_even : Even T.card := by
        rw [Finset.card_image_of_injOn hπ_inj]
        exact hU_even
      obtain ⟨ℓ₀, hodd₀⟩ := ih T hT_span hT_even
      have hsec₀ : ℓ₀ ∈ secantDirections T := by
        by_contra hnot
        rw [lineProjectionCount_eq_card_of_notMem_secantDirections hnot] at hodd₀
        exact (Nat.not_odd_iff_even.mpr hT_even) hodd₀
      rw [mem_secantDirections_iff] at hsec₀
      rcases hsec₀ with ⟨y₁, hy₁, y₂, hy₂, hy_ne, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hy_ne (h ▸ rfl)
      let ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
        Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm)
      let ℓ₀' := Projectivization.mk ℝ (π q - π p) (sub_ne_zero.mpr hy_ne.symm)
      have hT_img : (ℓ₀'.submodule.mkQ '' (T : Set (EuclideanSpace ℝ (Fin m)))) =
          ((ℓ₀'.submodule.mkQ.comp π) '' (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
        ext y
        simp [T]
      refine ⟨ℓ, ?_⟩
      convert hodd₀ using 1
      rw [lineProjectionCount_def, lineProjectionCount_def, hT_img]
      refine ncard_image_eq_of_kernel_eq fun r hr s hs ↦ ?_
      by_cases hrs : r = s
      · subst hrs
        simp only
      · have hπrs : π r ≠ π s := fun h ↦ hrs (hπ_inj hr hs h)
        change ℓ.submodule.mkQ r = ℓ.submodule.mkQ s ↔
          ℓ₀'.submodule.mkQ (π r) = ℓ₀'.submodule.mkQ (π s)
        rw [mkQ_eq_iff_projectivization_mk_eq r s hrs ℓ,
          mkQ_eq_iff_projectivization_mk_eq (π r) (π s) hπrs ℓ₀',
          projectivization_mk_eq_iff_areParallelVec,
          projectivization_mk_eq_iff_areParallelVec]
        constructor
        · rintro ⟨c, hc, h⟩
          exact ⟨c, hc, by rw [← map_sub, h, map_smul, map_sub]⟩
        · intro hpar
          exact hπ_par r hr s hs p hp q hq hrs hpq hpar

end DimensionMonotonicity

end EuclideanGeometry
