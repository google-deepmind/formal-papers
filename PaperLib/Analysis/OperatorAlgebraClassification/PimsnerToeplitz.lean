module

public import PaperLib.Analysis.OperatorAlgebraClassification.CrossedUniversal
public import PaperLib.Analysis.OperatorAlgebraClassification.TrivialToeplitz

/-!
# Pimsner–Voiculescu Toeplitz Extension $\mathcal{T}(A, \alpha)$

Constructs the Pimsner–Voiculescu Toeplitz algebra `PVToeplitz π α` as a closed-graph
$C^*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{N}, H)) \times (A \rtimes_\alpha \mathbb{Z})$
via the positive-half compression $P_+ x P_+ : \ell^2(\mathbb{N}, H) \to \ell^2(\mathbb{N}, H)$
of the regular representation on $\ell^2(\mathbb{Z}, H)$, yielding the short exact sequence
$$0 \longrightarrow \mathcal{K}_\pi(A) \xrightarrow{\;\mathrm{incl}\;}
  \mathrm{PVToeplitz}\,\pi\,\alpha \xrightarrow{\;\mathrm{symHom}\;}
  \mathrm{CrossedProductZ}\,\pi\,\alpha \longrightarrow 0.$$

## Main declarations

- `posInclZ`, `posProjZ`: isometric inclusion $P_+^* : \ell^2(\mathbb{N}, H) \hookrightarrow
  \ell^2(\mathbb{Z}, H)$ and its adjoint projection $P_+ : \ell^2(\mathbb{Z}, H) \to
  \ell^2(\mathbb{N}, H)$.
- `twistDiagRep`: twisted diagonal representation
  $(\pi_\alpha^{\mathrm{diag}}(a)\,\xi)(n) = \pi(\alpha^{-n}(a))(\xi(n))$.
- `pvToeplitzSection`: positive-half compression $x \mapsto P_+ x P_+$ on `CrossedProductZ π α`,
  multiplicative modulo `compactSubalgebra (toNonUnitalRep π)`.
- `pvToeplitzSubalgebra`, `PVToeplitz`, `PVToeplitz.opHom`, `PVToeplitz.symHom`,
  `PVToeplitz.sectionLift`, `PVToeplitz.incl`, `PVToeplitz.baseIncl`, `PVToeplitz.iso`:
  closed-graph Toeplitz $C^*$-algebra, structural homomorphisms, generators, and exactness
  (`PVToeplitz.incl_injective`, `PVToeplitz.symHom_surjective`, `PVToeplitz.exact`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 1: Positive-Half Compression and Twisted Diagonal Representation -/

section PVSection

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hasSum_posInclZ_norm_rpow (ξ : HilbertSeq H) :
    HasSum (fun k : ℤ ↦ ‖if 0 ≤ k then ξ k.toNat else 0‖ ^ (2 : ENNReal).toReal)
      (‖ξ‖ ^ (2 : ENNReal).toReal) := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hnat : HasSum (fun n : ℕ ↦ ‖ξ n‖ ^ (2 : ENNReal).toReal)
      (‖ξ‖ ^ (2 : ENNReal).toReal) := lp.hasSum_norm hpos ξ
  refine (Nat.cast_injective.hasSum_iff (f := fun k : ℤ ↦
      ‖if 0 ≤ k then ξ k.toNat else 0‖ ^ (2 : ENNReal).toReal) ?_).mp ?_
  · intro k hk
    have hlt : ¬ (0 ≤ k) := fun h0 ↦ hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
    simp only [hlt, ↓reduceIte, norm_zero, Real.zero_rpow hpos.ne']
  · simpa only [Function.comp_def, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using hnat

/-- Extending an $\ell^2(\mathbb{N}, H)$ sequence by $0$ on negative indices lies in
$\ell^2(\mathbb{Z}, H)$. -/
lemma memℓp_posInclZ (ξ : HilbertSeq H) :
    Memℓp (fun k : ℤ ↦ if 0 ≤ k then ξ k.toNat else 0) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  exact (hasSum_posInclZ_norm_rpow H ξ).summable

/-- Raw sequence map extending $\ell^2(\mathbb{N}, H)$ to $\ell^2(\mathbb{Z}, H)$ by $0$. -/
noncomputable def posInclZFun (ξ : HilbertSeq H) : HilbertZ H :=
  ⟨fun k ↦ if 0 ≤ k then ξ k.toNat else 0, memℓp_posInclZ H ξ⟩

/-- The raw zero-extension map `posInclZFun H` preserves $\ell^2$-norms. -/
lemma norm_posInclZFun (ξ : HilbertSeq H) : ‖posInclZFun H ξ‖ = ‖ξ‖ := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
  exact (lp.hasSum_norm hpos (posInclZFun H ξ)).unique (hasSum_posInclZ_norm_rpow H ξ)

/-- Isometric inclusion $P_+^* : \ell^2(\mathbb{N}, H) \hookrightarrow \ell^2(\mathbb{Z}, H)$
extending sequences by $0$ on negative indices. -/
noncomputable def posInclZ : HilbertSeq H →L[ℂ] HilbertZ H :=
  LinearIsometry.toContinuousLinearMap
    { toFun := posInclZFun H
      map_add' := fun ξ η ↦ by
        ext k
        change (if 0 ≤ k then (ξ + η) k.toNat else 0) =
          (if 0 ≤ k then ξ k.toNat else 0) + (if 0 ≤ k then η k.toNat else 0)
        split_ifs <;> simp
      map_smul' := fun c ξ ↦ by
        ext k
        change (if 0 ≤ k then (c • ξ) k.toNat else 0) =
          c • (if 0 ≤ k then ξ k.toNat else 0)
        split_ifs <;> simp
      norm_map' := norm_posInclZFun H }

/-- Coordinate formula for the positive-half inclusion `posInclZ H`. -/
@[simp] lemma posInclZ_apply (ξ : HilbertSeq H) (k : ℤ) :
    posInclZ H ξ k = if 0 ≤ k then ξ k.toNat else 0 := rfl

/-- On nonnegative integer coordinates, `posInclZ H ξ` recovers `ξ n`. -/
lemma posInclZ_apply_ofNat (ξ : HilbertSeq H) (n : ℕ) :
    posInclZ H ξ (n : ℤ) = ξ n := by
  simp

/-- On negative integer coordinates, `posInclZ H ξ` vanishes. -/
lemma posInclZ_apply_neg (ξ : HilbertSeq H) {k : ℤ} (hk : k < 0) :
    posInclZ H ξ k = 0 := by
  have hnot : ¬ (0 ≤ k) := not_le.mpr hk
  simp [hnot]

/-- The positive-half inclusion `posInclZ H` is isometric. -/
lemma norm_posInclZ_apply (ξ : HilbertSeq H) : ‖posInclZ H ξ‖ = ‖ξ‖ :=
  norm_posInclZFun H ξ

/-- Operator norm bound `‖posInclZ H‖ ≤ 1`. -/
lemma norm_posInclZ_le : ‖posInclZ H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul, norm_posInclZ_apply]

/-- Composing `posInclZ H` with the $n$-th coordinate inclusion gives the bilateral coordinate
inclusion at `(n : ℤ)`. -/
lemma posInclZ_comp_coordIncl (n : ℕ) :
    (posInclZ H).comp (coordIncl H n) = coordInclZ H (n : ℤ) := by
  ext v k
  rw [ContinuousLinearMap.comp_apply, posInclZ_apply, coordIncl_apply, coordInclZ_apply,
    lp.single_apply, lp.single_apply]
  by_cases h0 : 0 ≤ k
  · simp only [h0, ↓reduceIte]
    by_cases hkn : k = (n : ℤ)
    · subst hkn; simp
    · have hne : k.toNat ≠ n := fun h ↦ hkn (by omega)
      simp [hne, hkn]
  · have hne : k ≠ (n : ℤ) := by omega
    simp [h0, hne]

/-- Orthogonal projection $P_+ : \ell^2(\mathbb{Z}, H) \to \ell^2(\mathbb{N}, H)$ restricting
a bilateral sequence to its nonnegative coordinates. -/
noncomputable def posProjZ [CompleteSpace H] : HilbertZ H →L[ℂ] HilbertSeq H :=
  (posInclZ H).adjoint

/-- Definitional identification `(posInclZ H).adjoint = posProjZ H`. -/
lemma adjoint_posInclZ [CompleteSpace H] : (posInclZ H).adjoint = posProjZ H := rfl

/-- The adjoint of `posProjZ H` is `posInclZ H`. -/
lemma adjoint_posProjZ [CompleteSpace H] : (posProjZ H).adjoint = posInclZ H :=
  ContinuousLinearMap.adjoint_adjoint _

/-- Coordinate formula for the positive-half projection `posProjZ H`. -/
@[simp] lemma posProjZ_apply [CompleteSpace H] (η : HilbertZ H) (n : ℕ) :
    posProjZ H η n = η (n : ℤ) := by
  apply ext_inner_left ℂ
  intro v
  have h1 : ⟪v, posProjZ H η n⟫_ℂ = ⟪coordIncl H n v, posProjZ H η⟫_ℂ := by
    rw [coordIncl_apply, lp.inner_single_left]
  have h2 : ⟪coordIncl H n v, posProjZ H η⟫_ℂ = ⟪posInclZ H (coordIncl H n v), η⟫_ℂ := by
    rw [posProjZ, ContinuousLinearMap.adjoint_inner_right]
  have h3 : posInclZ H (coordIncl H n v) = coordInclZ H (n : ℤ) v :=
    DFunLike.congr_fun (posInclZ_comp_coordIncl H n) v
  rw [h1, h2, h3, coordInclZ_apply, lp.inner_single_left]

/-- Left-inverse identity $P_+ P_+^* = 1$ on $\ell^2(\mathbb{N}, H)$. -/
lemma posProjZ_comp_posInclZ [CompleteSpace H] :
    (posProjZ H).comp (posInclZ H) = 1 := by
  ext ξ n
  simp

/-- Operator norm bound `‖posProjZ H‖ ≤ 1`. -/
lemma norm_posProjZ_le [CompleteSpace H] : ‖posProjZ H‖ ≤ 1 := by
  rw [posProjZ, ContinuousLinearMap.adjoint.norm_map]
  exact norm_posInclZ_le H

/-- Positive-half compression of the $k$-th bilateral shift equals `shiftPow H k`. -/
lemma posProjZ_comp_bilatShiftPow_comp_posInclZ [CompleteSpace H] (k : ℤ) :
    (posProjZ H).comp ((bilatShiftPow H k).comp (posInclZ H)) = shiftPow H k := by
  ext ξ n
  simp only [ContinuousLinearMap.comp_apply, posProjZ_apply, bilatShiftPow_apply, posInclZ_apply]
  cases k with
  | ofNat m =>
    have hpow : ∀ r : ℕ, ∀ (ζ : HilbertSeq H) (j : ℕ),
        (hilbertShift H ^ r) ζ j = if r ≤ j then ζ (j - r) else 0 := by
      intro r
      induction r with
      | zero => intro ζ j; simp
      | succ r ih =>
        intro ζ j
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        cases j with
        | zero => simp [hilbertShift_apply_zero]
        | succ j =>
          rw [hilbertShift_apply_succ, ih]
          by_cases h : r ≤ j
          · have h' : r + 1 ≤ j + 1 := Nat.succ_le_succ h
            simp only [h, h', ↓reduceIte, Nat.succ_sub_succ_eq_sub]
          · have h' : ¬ (r + 1 ≤ j + 1) := fun h1 ↦ h (Nat.le_of_succ_le_succ h1)
            simp only [h, h', ↓reduceIte]
    change (if 0 ≤ (n : ℤ) - (m : ℤ) then ξ ((n : ℤ) - (m : ℤ)).toNat else 0) =
      (hilbertShift H ^ m) ξ n
    rw [hpow m ξ n]
    by_cases hmn : m ≤ n
    · have h0 : 0 ≤ (n : ℤ) - (m : ℤ) := by omega
      have hto : ((n : ℤ) - (m : ℤ)).toNat = n - m := by omega
      simp only [h0, hmn, hto, ↓reduceIte]
    · have h0 : ¬ (0 ≤ (n : ℤ) - (m : ℤ)) := by omega
      simp only [h0, hmn, ↓reduceIte]
  | negSucc m =>
    have hpow : ∀ r : ℕ, ∀ (ζ : HilbertSeq H) (j : ℕ),
        (star (hilbertShift H) ^ r) ζ j = ζ (j + r) := by
      intro r
      induction r with
      | zero => intro ζ j; simp
      | succ r ih =>
        intro ζ j
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          star_hilbertShift_apply, ih]
        exact congrArg (fun k ↦ ζ k) (by omega)
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, shiftPow_neg_ofNat, hpow (m + 1) ξ n]
    have h0 : 0 ≤ (n : ℤ) - (-((m + 1 : ℕ) : ℤ)) := by omega
    have hto : ((n : ℤ) - (-((m + 1 : ℕ) : ℤ))).toNat = n + (m + 1) := by omega
    simp only [h0, hto, ↓reduceIte]

variable {H}

/-- Twisted diagonal representation on $\ell^2(\mathbb{N}, H)$:
$(\pi_\alpha^{\mathrm{diag}}(a)\,\xi)(n) = \pi(\alpha^{-n}(a))(\xi(n))$. -/
noncomputable def twistDiagRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun a := diagOp (fun n : ℕ ↦ π (autZp α (-(n : ℤ)) a)) (norm_nonneg a) fun n ↦
    (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _).trans
      (NonUnitalStarAlgHom.norm_apply_le (autZp α (-(n : ℤ))).toNonUnitalStarAlgHom a)
  map_one' := by
    ext ξ n
    simp [diagOp_apply]
  map_mul' a b := by
    ext ξ n
    change π (autZp α (-(n : ℤ)) (a * b)) (ξ n) =
      π (autZp α (-(n : ℤ)) a) (π (autZp α (-(n : ℤ)) b) (ξ n))
    rw [map_mul, map_mul]; rfl
  map_zero' := by
    ext ξ n
    simp [diagOp_apply]
  map_add' a b := by
    ext ξ n
    change π (autZp α (-(n : ℤ)) (a + b)) (ξ n) =
      π (autZp α (-(n : ℤ)) a) (ξ n) + π (autZp α (-(n : ℤ)) b) (ξ n)
    rw [map_add, map_add]; rfl
  commutes' c := by
    ext ξ n
    change π (autZp α (-(n : ℤ)) (algebraMap ℂ A c)) (ξ n) = c • ξ n
    have hc : autZp α (-(n : ℤ)) (algebraMap ℂ A c) = algebraMap ℂ A c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have hπc : π (algebraMap ℂ A c) = algebraMap ℂ (H →L[ℂ] H) c := π.commutes c
    rw [hc, hπc]; rfl
  map_star' a := by
    have h := diagOp_star (fun n : ℕ ↦ π (autZp α (-(n : ℤ)) a)) (norm_nonneg a) fun n ↦
      (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _).trans
        (NonUnitalStarAlgHom.norm_apply_le (autZp α (-(n : ℤ))).toNonUnitalStarAlgHom a)
    ext ξ n
    rw [h]
    change π (autZp α (-(n : ℤ)) (star a)) (ξ n) = star (π (autZp α (-(n : ℤ)) a)) (ξ n)
    rw [map_star, map_star]

/-- Coordinate formula for the twisted diagonal representation `twistDiagRep π α`. -/
@[simp] lemma twistDiagRep_apply {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (ξ : HilbertSeq H) (n : ℕ) :
    twistDiagRep π α a ξ n = π (autZp α (-(n : ℤ)) a) (ξ n) := rfl

/-- `twistDiagRep π α a` intertwines the $i$-th coordinate inclusion with
`π (autZp α (-(i : ℤ)) a)`. -/
lemma twistDiagRep_comp_coordIncl {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (i : ℕ) :
    (twistDiagRep π α a).comp (coordIncl H i) =
      (coordIncl H i).comp (π (autZp α (-(i : ℤ)) a)) := by
  ext v k
  change π (autZp α (-(k : ℤ)) a) ((lp.single 2 i v : HilbertSeq H) k) =
    (lp.single 2 i (π (autZp α (-(i : ℤ)) a) v) : HilbertSeq H) k
  rw [lp.single_apply, lp.single_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- The positive-half inclusion intertwines `twistDiagRep π α a` with `regularRep π α a`. -/
lemma posInclZ_comp_twistDiagRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    (posInclZ H).comp (twistDiagRep π α a) = (regularRep π α a).comp (posInclZ H) := by
  ext ξ k
  simp only [ContinuousLinearMap.comp_apply, posInclZ_apply, twistDiagRep_apply, regularRep_apply]
  by_cases h0 : 0 ≤ k
  · have hto : (k.toNat : ℤ) = k := Int.toNat_of_nonneg h0
    simp only [h0, hto, ↓reduceIte]
  · simp only [h0, ↓reduceIte, map_zero]

/-- Covariance of the unilateral shift with `twistDiagRep π α`:
$S \pi_\alpha^{\mathrm{diag}}(a) = \pi_\alpha^{\mathrm{diag}}(\alpha(a)) S$. -/
lemma hilbertShift_mul_twistDiagRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    hilbertShift H * twistDiagRep π α a = twistDiagRep π α (α a) * hilbertShift H := by
  ext ξ n
  cases n with
  | zero =>
    change hilbertShift H (twistDiagRep π α a ξ) 0 =
      twistDiagRep π α (α a) (hilbertShift H ξ) 0
    simp [hilbertShift_apply_zero]
  | succ m =>
    change hilbertShift H (twistDiagRep π α a ξ) (m + 1) =
      twistDiagRep π α (α a) (hilbertShift H ξ) (m + 1)
    rw [hilbertShift_apply_succ, twistDiagRep_apply, twistDiagRep_apply, hilbertShift_apply_succ]
    congr 2
    rw [← autZp_one α a, ← autZp_add]
    congr 2; push_cast; ring

/-- Adjoint covariance of the unilateral shift with `twistDiagRep π α`:
$S^* \pi_\alpha^{\mathrm{diag}}(a) = \pi_\alpha^{\mathrm{diag}}(\alpha^{-1}(a)) S^*$. -/
lemma star_hilbertShift_mul_twistDiagRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    star (hilbertShift H) * twistDiagRep π α a =
      twistDiagRep π α (α.symm a) * star (hilbertShift H) := by
  ext ξ n
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, star_hilbertShift_apply, twistDiagRep_apply,
    twistDiagRep_apply, star_hilbertShift_apply]
  congr 2
  rw [← autZp_neg_one α a, ← autZp_add]
  congr 2; push_cast; ring

/-- Covariance of signed shift powers `shiftPow H k` with `twistDiagRep π α`. -/
lemma shiftPow_mul_twistDiagRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    shiftPow H k * twistDiagRep π α a =
      twistDiagRep π α (autZp α k a) * shiftPow H k := by
  cases k with
  | ofNat m =>
    change hilbertShift H ^ m * twistDiagRep π α a =
      twistDiagRep π α (autZp α (m : ℤ) a) * hilbertShift H ^ m
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih a, ← mul_assoc, hilbertShift_mul_twistDiagRep, mul_assoc]
      congr 2
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, shiftPow_neg_ofNat]
    have hstar : ∀ r : ℕ, ∀ b : A,
        star (hilbertShift H) ^ r * twistDiagRep π α b =
          twistDiagRep π α (autZp α (-(r : ℤ)) b) * star (hilbertShift H) ^ r := by
      intro r
      induction r with
      | zero => intro b; simp
      | succ r ih =>
        intro b
        rw [pow_succ', mul_assoc, ih b, ← mul_assoc, star_hilbertShift_mul_twistDiagRep, mul_assoc]
        congr 2
        rw [← autZp_neg_one α, ← autZp_add]
        congr 2; push_cast; ring
    exact hstar (m + 1) a

private lemma mem_iSup_compactEmbed' {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {y : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hy : y ∈ (⨆ k : ℕ, (compactEmbed π (k + 1)).range :
      NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H))) :
    ∃ (n : ℕ) (M : NonUnitalMatrix (n + 1) A), compactEmbed π (n + 1) M = y := by
  have hmono : Monotone (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := by
    intro k m hkm x ⟨M, hM⟩
    exact ⟨nonUnitalMatrixPad (Nat.add_le_add_right hkm 1) M, by
      rw [← hM]
      exact DFunLike.congr_fun (compactEmbed_comp_pad π (Nat.add_le_add_right hkm 1)) M⟩
  have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := hmono.directed_le
  let U : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    { carrier := ⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set (HilbertSeq H →L[ℂ] HilbertSeq H))
      add_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, add_mem (him hi) (hjm hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (compactEmbed π 1).range⟩
      mul_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, mul_mem (him hi) (hjm hj)⟩
      smul_mem' := fun c {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, SMulMemClass.smul_mem c hi⟩
      star_mem' := fun {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  have hle : (⨆ k : ℕ, (compactEmbed π (k + 1)).range) ≤ U :=
    iSup_le fun k _ hz ↦ Set.mem_iUnion.mpr ⟨k, hz⟩
  obtain ⟨n, M, hM⟩ := Set.mem_iUnion.mp (hle hy)
  exact ⟨n, M, hM⟩

/-- Left multiplication by `twistDiagRep π α a` preserves `compactSubalgebra (toNonUnitalRep π)`. -/
lemma twistDiagRep_mul_mem_compactSubalgebra {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A)
    {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra (toNonUnitalRep π)) :
    twistDiagRep π α a * x ∈ compactSubalgebra (toNonUnitalRep π) := by
  have hclosed : IsClosed {y : HilbertSeq H →L[ℂ] HilbertSeq H |
      twistDiagRep π α a * y ∈ compactSubalgebra (toNonUnitalRep π)} :=
    (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (fun y hy ↦ ?_) hclosed hx
  obtain ⟨n, M, rfl⟩ := mem_iSup_compactEmbed' (toNonUnitalRep π) hy
  let M' : NonUnitalMatrix (n + 1) A :=
    ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        Unitization.inr (autZp α (-(i.val : ℤ)) a * (nonUnitalMatrixVal (n + 1) A M i j).snd)),
      fun i j ↦ by change unitizationFstHom A (Unitization.inr _) = 0; simp⟩
  have heq : twistDiagRep π α a * compactEmbed (toNonUnitalRep π) (n + 1) M =
      compactEmbed (toNonUnitalRep π) (n + 1) M' := by
    change twistDiagRep π α a * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (n + 1) A M' i j).snd).comp (coordEval H j.val))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (twistDiagRep π α a).comp ((coordIncl H i.val).comp
        ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) = _
    rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
      ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (π (autZp α (-(i.val : ℤ)) a))]
    have hmul : (π (autZp α (-(i.val : ℤ)) a)).comp
        (π (nonUnitalMatrixVal (n + 1) A M i j).snd) =
        π (nonUnitalMatrixVal (n + 1) A M' i j).snd := by
      change π (autZp α (-(i.val : ℤ)) a) * π (nonUnitalMatrixVal (n + 1) A M i j).snd =
        π (autZp α (-(i.val : ℤ)) a * (nonUnitalMatrixVal (n + 1) A M i j).snd)
      exact (map_mul π _ _).symm
    rw [hmul]
  change twistDiagRep π α a * compactEmbed (toNonUnitalRep π) (n + 1) M ∈
    compactSubalgebra (toNonUnitalRep π)
  rw [heq]
  exact NonUnitalStarSubalgebra.le_topologicalClosure _
    (le_iSup (fun k ↦ (compactEmbed (toNonUnitalRep π) (k + 1)).range) n ⟨M', rfl⟩)

/-- Right multiplication by `twistDiagRep π α a` preserves
`compactSubalgebra (toNonUnitalRep π)`. -/
lemma mul_twistDiagRep_mem_compactSubalgebra {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A)
    {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra (toNonUnitalRep π)) :
    x * twistDiagRep π α a ∈ compactSubalgebra (toNonUnitalRep π) := by
  have h1 := twistDiagRep_mul_mem_compactSubalgebra π α (star a) (star_mem hx)
  have h2 := star_mem h1
  simpa [star_mul, map_star] using h2

/-- Positive-half Toeplitz compression $x \mapsto P_+ x P_+ \in \mathcal{B}(\ell^2(\mathbb{N}, H))$
on `CrossedProductZ π α`. -/
noncomputable def pvToeplitzSection {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α) :
    HilbertSeq H →L[ℂ] HilbertSeq H :=
  (posProjZ H).comp ((CrossedProductZ.val π α x).comp (posInclZ H))

/-- The positive-half compression `pvToeplitzSection π α` is contractive. -/
lemma norm_pvToeplitzSection_le {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α) :
    ‖pvToeplitzSection π α x‖ ≤ ‖x‖ := by
  calc ‖pvToeplitzSection π α x‖
      ≤ ‖posProjZ H‖ * ‖(CrossedProductZ.val π α x).comp (posInclZ H)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖CrossedProductZ.val π α x‖ * ‖posInclZ H‖) := by
        gcongr
        · exact norm_posProjZ_le H
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖CrossedProductZ.val π α x‖ * 1) := by
        gcongr; exact norm_posInclZ_le H
    _ = ‖x‖ := by simp

/-- The Toeplitz compression maps `0` to `0`. -/
lemma pvToeplitzSection_zero {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    pvToeplitzSection π α 0 = 0 := by
  simp [pvToeplitzSection]

/-- The Toeplitz compression maps `1` to `1`. -/
lemma pvToeplitzSection_one {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    pvToeplitzSection π α 1 = 1 := by
  ext ξ n; simp [pvToeplitzSection]

/-- Additivity of the Toeplitz compression `pvToeplitzSection π α`. -/
lemma pvToeplitzSection_add {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x y : CrossedProductZ π α) :
    pvToeplitzSection π α (x + y) =
      pvToeplitzSection π α x + pvToeplitzSection π α y := by
  ext ξ n; simp [pvToeplitzSection]

/-- Complex-linearity of the Toeplitz compression `pvToeplitzSection π α`. -/
lemma pvToeplitzSection_smul {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℂ) (x : CrossedProductZ π α) :
    pvToeplitzSection π α (c • x) = c • pvToeplitzSection π α x := by
  ext ξ n; simp [pvToeplitzSection]

/-- Subtraction compatibility of `pvToeplitzSection π α`. -/
lemma pvToeplitzSection_sub {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x y : CrossedProductZ π α) :
    pvToeplitzSection π α (x - y) =
      pvToeplitzSection π α x - pvToeplitzSection π α y := by
  ext ξ n; simp [pvToeplitzSection]

/-- Star-preservation of the Toeplitz compression `pvToeplitzSection π α`. -/
lemma pvToeplitzSection_star {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α) :
    pvToeplitzSection π α (star x) = star (pvToeplitzSection π α x) := by
  rw [pvToeplitzSection, pvToeplitzSection, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_posInclZ, adjoint_posProjZ,
    ContinuousLinearMap.comp_assoc]

/-- Continuity of the Toeplitz compression `pvToeplitzSection π α`. -/
lemma continuous_pvToeplitzSection {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    Continuous (pvToeplitzSection π α) := by
  refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← pvToeplitzSection_sub]
  exact ENNReal.ofReal_le_ofReal (norm_pvToeplitzSection_le π α (x - y))

/-- On the base subalgebra `CrossedProductZ.incl π α`, the Toeplitz compression equals
`twistDiagRep π α`. -/
lemma pvToeplitzSection_incl {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    pvToeplitzSection π α (CrossedProductZ.incl π α a) = twistDiagRep π α a := by
  rw [pvToeplitzSection, CrossedProductZ.val_incl, ← posInclZ_comp_twistDiagRep,
    ← ContinuousLinearMap.comp_assoc, posProjZ_comp_posInclZ]
  rfl

/-- The Toeplitz compression sends the $k$-th unitary shift power to `shiftPow H k`. -/
lemma pvToeplitzSection_shift_zpow {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) :
    pvToeplitzSection π α
        ((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) :
          CrossedProductZ π α) = shiftPow H k := by
  rw [pvToeplitzSection, CrossedProductZ.val_shift_zpow, posProjZ_comp_bilatShiftPow_comp_posInclZ]

/-- The Toeplitz compression sends the generating unitary shift to `hilbertShift H`. -/
lemma pvToeplitzSection_shift {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    pvToeplitzSection π α (CrossedProductZ.shift π α : CrossedProductZ π α) =
      hilbertShift H := by
  simpa only [zpow_one, shiftPow_one] using pvToeplitzSection_shift_zpow π α 1

/-- The Toeplitz compression sends a monomial $U^k \iota(a)$ to
`shiftPow H k * twistDiagRep π α a`. -/
lemma pvToeplitzSection_shift_zpow_mul_incl {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    pvToeplitzSection π α
        (((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) :
            CrossedProductZ π α) * CrossedProductZ.incl π α a) =
      shiftPow H k * twistDiagRep π α a := by
  rw [pvToeplitzSection, map_mul, CrossedProductZ.val_shift_zpow, CrossedProductZ.val_incl]
  change (posProjZ H).comp (((bilatShiftPow H k).comp (regularRep π α a)).comp (posInclZ H)) =
    (shiftPow H k).comp (twistDiagRep π α a)
  rw [ContinuousLinearMap.comp_assoc (bilatShiftPow H k), ← posInclZ_comp_twistDiagRep,
    ← ContinuousLinearMap.comp_assoc (bilatShiftPow H k),
    ← ContinuousLinearMap.comp_assoc (posProjZ H),
    posProjZ_comp_bilatShiftPow_comp_posInclZ]

/-- Formula for `pvToeplitzSection π α` on a crossed-product polynomial `CrossedProductZ.poly`. -/
lemma pvToeplitzSection_poly {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    pvToeplitzSection π α (CrossedProductZ.poly π α c) =
      c.sum fun k a ↦ shiftPow H k * twistDiagRep π α a := by
  rw [CrossedProductZ.poly_eq_sum, Finsupp.sum, Finsupp.sum]
  have hsum : ∀ (s : Finset ℤ) (f : ℤ → CrossedProductZ π α),
      pvToeplitzSection π α (∑ k ∈ s, f k) = ∑ k ∈ s, pvToeplitzSection π α (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [pvToeplitzSection_zero]
    | cons a s ha ih => simp only [Finset.sum_cons, pvToeplitzSection_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ pvToeplitzSection_shift_zpow_mul_incl π α k (c k)

/-- Left multiplication by `pvToeplitzSection π α x` preserves
`compactSubalgebra (toNonUnitalRep π)`. -/
lemma pvToeplitzSection_mul_mem_compactSubalgebra {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α)
    {k : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hk : k ∈ compactSubalgebra (toNonUnitalRep π)) :
    pvToeplitzSection π α x * k ∈ compactSubalgebra (toNonUnitalRep π) := by
  have hclosed : IsClosed {y : CrossedProductZ π α |
      pvToeplitzSection π α y * k ∈ compactSubalgebra (toNonUnitalRep π)} :=
    (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage
      ((continuous_pvToeplitzSection π α).mul continuous_const)
  refine closure_minimal (fun y hy ↦ ?_) hclosed (CrossedProductZ.dense_range_poly π α x)
  obtain ⟨c, rfl⟩ := hy
  change pvToeplitzSection π α (CrossedProductZ.poly π α c) * k ∈
    compactSubalgebra (toNonUnitalRep π)
  rw [pvToeplitzSection_poly, Finsupp.sum, Finset.sum_mul]
  refine sum_mem fun m _ ↦ ?_
  rw [mul_assoc]
  exact shiftPow_mul_mem_compactSubalgebra (toNonUnitalRep π) m
    (twistDiagRep_mul_mem_compactSubalgebra π α (c m) hk)

/-- Right multiplication by `pvToeplitzSection π α x` preserves
`compactSubalgebra (toNonUnitalRep π)`. -/
lemma mul_pvToeplitzSection_mem_compactSubalgebra {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α)
    {k : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hk : k ∈ compactSubalgebra (toNonUnitalRep π)) :
    k * pvToeplitzSection π α x ∈ compactSubalgebra (toNonUnitalRep π) := by
  have h1 := pvToeplitzSection_mul_mem_compactSubalgebra π α (star x) (star_mem hk)
  have h2 := star_mem h1
  simpa [star_mul, pvToeplitzSection_star] using h2

private lemma shiftPow_mul_sub_mem {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k l : ℤ) :
    shiftPow H k * shiftPow H l - shiftPow H (k + l) ∈
      compactSubalgebra (toNonUnitalRep π) := by
  have h := shiftPow_mul_sub_mem_compactSubalgebra (toNonUnitalRep π) (1 : A) k l
  rwa [diagRep_toNonUnitalRep_one, mul_one] at h

/-- Semi-multiplicativity of the Toeplitz compression: $P_+ x P_+ \cdot P_+ y P_+ - P_+ (xy) P_+$
lies in `compactSubalgebra (toNonUnitalRep π)`. -/
lemma pvToeplitzSection_mul_sub_mem_compactSubalgebra {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x y : CrossedProductZ π α) :
    pvToeplitzSection π α x * pvToeplitzSection π α y - pvToeplitzSection π α (x * y) ∈
      compactSubalgebra (toNonUnitalRep π) := by
  have hmon : ∀ (k l : ℤ) (a b : A),
      pvToeplitzSection π α (((CrossedProductZ.shift π α ^ k : unitary _) :
            CrossedProductZ π α) * CrossedProductZ.incl π α a) *
          pvToeplitzSection π α (((CrossedProductZ.shift π α ^ l : unitary _) :
            CrossedProductZ π α) * CrossedProductZ.incl π α b) -
        pvToeplitzSection π α ((((CrossedProductZ.shift π α ^ k : unitary _) :
            CrossedProductZ π α) * CrossedProductZ.incl π α a) *
          (((CrossedProductZ.shift π α ^ l : unitary _) :
            CrossedProductZ π α) * CrossedProductZ.incl π α b)) ∈
        compactSubalgebra (toNonUnitalRep π) := fun k l a b ↦ by
    rw [pvToeplitzSection_shift_zpow_mul_incl, pvToeplitzSection_shift_zpow_mul_incl]
    have hprod : (((CrossedProductZ.shift π α ^ k : unitary _) : CrossedProductZ π α) *
          CrossedProductZ.incl π α a) *
        (((CrossedProductZ.shift π α ^ l : unitary _) : CrossedProductZ π α) *
          CrossedProductZ.incl π α b) =
        ((CrossedProductZ.shift π α ^ (k + l) : unitary _) : CrossedProductZ π α) *
          CrossedProductZ.incl π α (autZp α (-l) a * b) := by
      apply CrossedProductZ.val_injective π α
      simp only [map_mul, CrossedProductZ.val_shift_zpow, CrossedProductZ.val_incl]
      rw [mul_assoc (bilatShiftPow H k), ← mul_assoc (regularRep π α a),
        regularRep_mul_bilatShiftPow, mul_assoc (bilatShiftPow H l), ← map_mul,
        ← mul_assoc (bilatShiftPow H k), bilatShiftPow_add]
    rw [hprod, pvToeplitzSection_shift_zpow_mul_incl]
    have hswap : twistDiagRep π α a * shiftPow H l =
        shiftPow H l * twistDiagRep π α (autZp α (-l) a) := by
      rw [shiftPow_mul_twistDiagRep, autZp_apply_neg]
    have hlhs : (shiftPow H k * twistDiagRep π α a) * (shiftPow H l * twistDiagRep π α b) =
        (shiftPow H k * shiftPow H l) * twistDiagRep π α (autZp α (-l) a * b) := by
      rw [mul_assoc (shiftPow H k), ← mul_assoc (twistDiagRep π α a), hswap,
        mul_assoc (shiftPow H l), ← map_mul, ← mul_assoc]
    rw [hlhs, ← sub_mul]
    exact mul_twistDiagRep_mem_compactSubalgebra π α _ (shiftPow_mul_sub_mem π k l)
  have hpoly : ∀ (c₁ c₂ : ℤ →₀ A),
      pvToeplitzSection π α (CrossedProductZ.poly π α c₁) *
          pvToeplitzSection π α (CrossedProductZ.poly π α c₂) -
        pvToeplitzSection π α (CrossedProductZ.poly π α c₁ * CrossedProductZ.poly π α c₂) ∈
        compactSubalgebra (toNonUnitalRep π) := fun c₁ c₂ ↦ by
    have hsum : ∀ (s : Finset ℤ) (f : ℤ → CrossedProductZ π α),
        pvToeplitzSection π α (∑ k ∈ s, f k) = ∑ k ∈ s, pvToeplitzSection π α (f k) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp [pvToeplitzSection_zero]
      | cons a s ha ih => simp only [Finset.sum_cons, pvToeplitzSection_add, ih]
    rw [CrossedProductZ.poly_eq_sum, CrossedProductZ.poly_eq_sum, Finsupp.sum, Finsupp.sum,
      hsum, hsum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [hsum]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun l _ ↦ hmon k l (c₁ k) (c₂ l)
  have hfix : ∀ (c₁ : ℤ →₀ A) (w : CrossedProductZ π α),
      pvToeplitzSection π α (CrossedProductZ.poly π α c₁) * pvToeplitzSection π α w -
        pvToeplitzSection π α (CrossedProductZ.poly π α c₁ * w) ∈
        compactSubalgebra (toNonUnitalRep π) := fun c₁ w ↦ by
    have hcl : IsClosed {z : CrossedProductZ π α |
        pvToeplitzSection π α (CrossedProductZ.poly π α c₁) * pvToeplitzSection π α z -
          pvToeplitzSection π α (CrossedProductZ.poly π α c₁ * z) ∈
          compactSubalgebra (toNonUnitalRep π)} :=
      (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage
        ((continuous_const.mul (continuous_pvToeplitzSection π α)).sub
          ((continuous_pvToeplitzSection π α).comp (continuous_const.mul continuous_id)))
    refine closure_minimal (fun z hz ↦ ?_) hcl (CrossedProductZ.dense_range_poly π α w)
    obtain ⟨c₂, rfl⟩ := hz
    exact hpoly c₁ c₂
  have hcl : IsClosed {z : CrossedProductZ π α |
      pvToeplitzSection π α z * pvToeplitzSection π α y - pvToeplitzSection π α (z * y) ∈
        compactSubalgebra (toNonUnitalRep π)} :=
    (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage
      (((continuous_pvToeplitzSection π α).mul continuous_const).sub
        ((continuous_pvToeplitzSection π α).comp (continuous_id.mul continuous_const)))
  refine closure_minimal (fun z hz ↦ ?_) hcl (CrossedProductZ.dense_range_poly π α x)
  obtain ⟨c₁, rfl⟩ := hz
  exact hfix c₁ y

end PVSection

/-! ### Section 2: Closed-Graph Pimsner–Voiculescu Toeplitz Algebra and Exact Sequence -/

section PVToeplitzDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed-graph Pimsner–Voiculescu Toeplitz subalgebra
$\mathcal{T}(A, \alpha) = \{(T, b) \in \mathcal{B}(\ell^2(\mathbb{N}, H)) \times
(A \rtimes_\alpha \mathbb{Z}) \mid T - P_+ b P_+ \in \mathcal{K}_\pi(A)\}$. -/
noncomputable def pvToeplitzSubalgebra {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    StarSubalgebra ℂ ((HilbertSeq H →L[ℂ] HilbertSeq H) × CrossedProductZ π α) where
  carrier := { x | x.1 - pvToeplitzSection π α x.2 ∈ compactSubalgebra (toNonUnitalRep π) }
  one_mem' := by
    change (1 : HilbertSeq H →L[ℂ] HilbertSeq H) - pvToeplitzSection π α 1 ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [pvToeplitzSection_one, sub_self]
    exact zero_mem _
  mul_mem' {x y} hx hy := by
    change x.1 * y.1 - pvToeplitzSection π α (x.2 * y.2) ∈
      compactSubalgebra (toNonUnitalRep π)
    set k₁ := x.1 - pvToeplitzSection π α x.2
    set k₂ := y.1 - pvToeplitzSection π α y.2
    have hx' : x.1 = k₁ + pvToeplitzSection π α x.2 := (sub_add_cancel x.1 _).symm
    have hy' : y.1 = k₂ + pvToeplitzSection π α y.2 := (sub_add_cancel y.1 _).symm
    have hdecomp : x.1 * y.1 - pvToeplitzSection π α (x.2 * y.2) =
        k₁ * k₂ + k₁ * pvToeplitzSection π α y.2 + pvToeplitzSection π α x.2 * k₂ +
          (pvToeplitzSection π α x.2 * pvToeplitzSection π α y.2 -
            pvToeplitzSection π α (x.2 * y.2)) := by
      rw [hx', hy']; noncomm_ring
    rw [hdecomp]
    exact add_mem
      (add_mem (add_mem (mul_mem hx hy)
        (mul_pvToeplitzSection_mem_compactSubalgebra π α y.2 hx))
        (pvToeplitzSection_mul_mem_compactSubalgebra π α x.2 hy))
      (pvToeplitzSection_mul_sub_mem_compactSubalgebra π α x.2 y.2)
  add_mem' {x y} hx hy := by
    change (x.1 + y.1) - pvToeplitzSection π α (x.2 + y.2) ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [pvToeplitzSection_add, add_sub_add_comm]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : HilbertSeq H →L[ℂ] HilbertSeq H) - pvToeplitzSection π α 0 ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [pvToeplitzSection_zero, sub_self]
    exact zero_mem _
  algebraMap_mem' c := by
    change algebraMap ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) c -
        pvToeplitzSection π α (algebraMap ℂ (CrossedProductZ π α) c) ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, pvToeplitzSection_smul,
      pvToeplitzSection_one, sub_self]
    exact zero_mem _
  star_mem' {x} hx := by
    change star x.1 - pvToeplitzSection π α (star x.2) ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [pvToeplitzSection_star, ← star_sub]
    exact star_mem hx

/-- The closed-graph Toeplitz subalgebra `pvToeplitzSubalgebra π α` is norm-closed. -/
instance isClosed_pvToeplitzSubalgebra {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    IsClosed (pvToeplitzSubalgebra π α :
      Set ((HilbertSeq H →L[ℂ] HilbertSeq H) × CrossedProductZ π α)) :=
  (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage
    (continuous_fst.sub ((continuous_pvToeplitzSection π α).comp continuous_snd))

/-- The Pimsner–Voiculescu Toeplitz $C^*$-algebra $\mathcal{T}(A, \alpha)$. -/
def PVToeplitz {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) : Type _ :=
  pvToeplitzSubalgebra π α

namespace PVToeplitz

variable {A : Type*} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)

/-- The $C^*$-algebra structure on `PVToeplitz π α` inherited from `pvToeplitzSubalgebra π α`. -/
noncomputable instance instCStarAlgebra : CStarAlgebra (PVToeplitz π α) :=
  inferInstanceAs (CStarAlgebra (pvToeplitzSubalgebra π α))

/-- The spectral partial order on `PVToeplitz π α`. -/
noncomputable instance instPartialOrder : PartialOrder (PVToeplitz π α) :=
  CStarAlgebra.spectralOrder (PVToeplitz π α)

/-- The spectral star-ordered ring structure on `PVToeplitz π α`. -/
noncomputable instance instStarOrderedRing : StarOrderedRing (PVToeplitz π α) :=
  CStarAlgebra.spectralOrderedRing (PVToeplitz π α)

/-- Constructor for `PVToeplitz π α`. -/
def mk (op : HilbertSeq H →L[ℂ] HilbertSeq H) (sym : CrossedProductZ π α)
    (h : op - pvToeplitzSection π α sym ∈ compactSubalgebra (toNonUnitalRep π)) :
    PVToeplitz π α :=
  ⟨(op, sym), h⟩

/-- Operator component of an element of `PVToeplitz π α`. -/
def op (x : PVToeplitz π α) : HilbertSeq H →L[ℂ] HilbertSeq H := x.val.1

/-- Symbol component of an element of `PVToeplitz π α`. -/
def sym (x : PVToeplitz π α) : CrossedProductZ π α := x.val.2

/-- The operator component of `mk π α T b h` is `T`. -/
@[simp] lemma op_mk (T : HilbertSeq H →L[ℂ] HilbertSeq H) (b : CrossedProductZ π α)
    (h : T - pvToeplitzSection π α b ∈ compactSubalgebra (toNonUnitalRep π)) :
    op π α (mk π α T b h) = T := rfl

/-- The symbol component of `mk π α T b h` is `b`. -/
@[simp] lemma sym_mk (T : HilbertSeq H →L[ℂ] HilbertSeq H) (b : CrossedProductZ π α)
    (h : T - pvToeplitzSection π α b ∈ compactSubalgebra (toNonUnitalRep π)) :
    sym π α (mk π α T b h) = b := rfl

/-- Extensionality for `PVToeplitz π α` in terms of its operator and symbol components. -/
@[ext] theorem ext {x y : PVToeplitz π α}
    (hop : op π α x = op π α y) (hsym : sym π α x = sym π α y) : x = y :=
  Subtype.ext (Prod.ext hop hsym)

/-- The norm on `PVToeplitz π α` is the maximum of the operator and symbol norms. -/
lemma norm_eq_max (x : PVToeplitz π α) :
    ‖x‖ = max ‖op π α x‖ ‖sym π α x‖ := rfl

/-- The operator component of `0` is `0`. -/
@[simp] lemma op_zero : op π α 0 = 0 := rfl

/-- The symbol component of `0` is `0`. -/
@[simp] lemma sym_zero : sym π α 0 = 0 := rfl

/-- The operator component of `1` is `1`. -/
@[simp] lemma op_one : op π α 1 = 1 := rfl

/-- The symbol component of `1` is `1`. -/
@[simp] lemma sym_one : sym π α 1 = 1 := rfl

/-- The operator component is additive. -/
@[simp] lemma op_add (x y : PVToeplitz π α) : op π α (x + y) = op π α x + op π α y := rfl

/-- The symbol component is additive. -/
@[simp] lemma sym_add (x y : PVToeplitz π α) : sym π α (x + y) = sym π α x + sym π α y := rfl

/-- The operator component preserves subtraction. -/
@[simp] lemma op_sub (x y : PVToeplitz π α) : op π α (x - y) = op π α x - op π α y := rfl

/-- The symbol component preserves subtraction. -/
@[simp] lemma sym_sub (x y : PVToeplitz π α) : sym π α (x - y) = sym π α x - sym π α y := rfl

/-- The operator component is multiplicative. -/
@[simp] lemma op_mul (x y : PVToeplitz π α) : op π α (x * y) = op π α x * op π α y := rfl

/-- The symbol component is multiplicative. -/
@[simp] lemma sym_mul (x y : PVToeplitz π α) : sym π α (x * y) = sym π α x * sym π α y := rfl

/-- The operator component commutes with scalar multiplication. -/
@[simp] lemma op_smul (c : ℂ) (x : PVToeplitz π α) : op π α (c • x) = c • op π α x := rfl

/-- The symbol component commutes with scalar multiplication. -/
@[simp] lemma sym_smul (c : ℂ) (x : PVToeplitz π α) : sym π α (c • x) = c • sym π α x := rfl

/-- The operator component preserves the star operation. -/
@[simp] lemma op_star (x : PVToeplitz π α) : op π α (star x) = star (op π α x) := rfl

/-- The symbol component preserves the star operation. -/
@[simp] lemma sym_star (x : PVToeplitz π α) : sym π α (star x) = star (sym π α x) := rfl

/-- Operator projection $\mathcal{T}(A, \alpha) \to \mathcal{B}(\ell^2(\mathbb{N}, H))$. -/
def opHom : PVToeplitz π α →⋆ₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun := op π α
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Evaluation formula for `opHom π α`. -/
@[simp] lemma opHom_apply (x : PVToeplitz π α) : opHom π α x = op π α x := rfl

/-- Symbol quotient $\mathcal{T}(A, \alpha) \to A \rtimes_\alpha \mathbb{Z}$. -/
def symHom : PVToeplitz π α →⋆ₐ[ℂ] CrossedProductZ π α where
  toFun := sym π α
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Evaluation formula for `symHom π α`. -/
@[simp] lemma symHom_apply (x : PVToeplitz π α) : symHom π α x = sym π α x := rfl

/-- Canonical Toeplitz linear section $b \mapsto (P_+ b P_+, b) \in \mathcal{T}(A, \alpha)$. -/
noncomputable def sectionLift (b : CrossedProductZ π α) : PVToeplitz π α :=
  mk π α (pvToeplitzSection π α b) b (by rw [sub_self]; exact zero_mem _)

/-- The operator component of `sectionLift π α b` is `pvToeplitzSection π α b`. -/
@[simp] lemma op_sectionLift (b : CrossedProductZ π α) :
    op π α (sectionLift π α b) = pvToeplitzSection π α b := rfl

/-- The symbol component of `sectionLift π α b` is `b`. -/
@[simp] lemma sym_sectionLift (b : CrossedProductZ π α) :
    sym π α (sectionLift π α b) = b := rfl

/-- Ideal inclusion $\mathcal{K}_\pi(A) \hookrightarrow \mathcal{T}(A, \alpha)$. -/
noncomputable def incl : CompactStabAlg (toNonUnitalRep π) →⋆ₙₐ[ℂ] PVToeplitz π α where
  toFun k := mk π α (compactVal (toNonUnitalRep π) k) 0 (by
    rw [pvToeplitzSection_zero, sub_zero]; exact k.property)
  map_zero' := ext π α rfl rfl
  map_add' _ _ := ext π α rfl (zero_add _).symm
  map_smul' _ _ := ext π α rfl (smul_zero _).symm
  map_mul' _ _ := ext π α rfl (zero_mul _).symm
  map_star' _ := ext π α rfl (star_zero _).symm

/-- The operator component of `incl π α k` is `compactVal (toNonUnitalRep π) k`. -/
@[simp] lemma op_incl (k : CompactStabAlg (toNonUnitalRep π)) :
    op π α (incl π α k) = compactVal (toNonUnitalRep π) k := rfl

/-- Elements in the image of the compact ideal inclusion `incl π α` have zero symbol. -/
@[simp] lemma sym_incl (k : CompactStabAlg (toNonUnitalRep π)) :
    sym π α (incl π α k) = 0 := rfl

/-- The ideal inclusion `incl π α : CompactStabAlg (toNonUnitalRep π) →⋆ₙₐ[ℂ] PVToeplitz π α` is
injective. -/
theorem incl_injective : Function.Injective (incl π α) := fun _ _ h ↦
  compactVal_injective (toNonUnitalRep π) (congrArg (op π α) h)

/-- The symbol quotient homomorphism `symHom π α` is surjective. -/
theorem symHom_surjective : Function.Surjective (symHom π α).toNonUnitalStarAlgHom :=
  fun b ↦ ⟨sectionLift π α b, rfl⟩

/-- Exactness at the middle term of the Toeplitz extension: $\ker(\mathrm{symHom}) =
\mathrm{range}(\mathrm{incl})$. -/
theorem exact (x : PVToeplitz π α) :
    (symHom π α).toNonUnitalStarAlgHom x = 0 ↔
      ∃ k : CompactStabAlg (toNonUnitalRep π), incl π α k = x := by
  constructor
  · intro hx
    have hmem : op π α x ∈ compactSubalgebra (toNonUnitalRep π) := by
      have hx' := x.property
      change op π α x - pvToeplitzSection π α (sym π α x) ∈
        compactSubalgebra (toNonUnitalRep π) at hx'
      have hsym0 : sym π α x = 0 := hx
      rw [hsym0, pvToeplitzSection_zero, sub_zero] at hx'
      exact hx'
    exact ⟨compactMk (toNonUnitalRep π) (op π α x) hmem, ext π α rfl hx.symm⟩
  · rintro ⟨k, rfl⟩; rfl

/-- Canonical embedding $A \hookrightarrow \mathcal{T}(A, \alpha)$,
$a \mapsto (\pi_\alpha^{\mathrm{diag}}(a), \mathrm{incl}(a))$. -/
noncomputable def baseIncl : A →⋆ₐ[ℂ] PVToeplitz π α where
  toFun a := mk π α (twistDiagRep π α a) (CrossedProductZ.incl π α a) (by
    rw [pvToeplitzSection_incl, sub_self]; exact zero_mem _)
  map_one' := ext π α (map_one _) (map_one _)
  map_mul' a b := ext π α (map_mul _ a b) (map_mul _ a b)
  map_zero' := ext π α (map_zero _) (map_zero _)
  map_add' a b := ext π α (map_add _ a b) (map_add _ a b)
  commutes' c := ext π α ((twistDiagRep π α).commutes c) ((CrossedProductZ.incl π α).commutes c)
  map_star' a := ext π α (map_star _ a) (map_star _ a)

/-- The operator component of `baseIncl π α a` is `twistDiagRep π α a`. -/
@[simp] lemma op_baseIncl (a : A) : op π α (baseIncl π α a) = twistDiagRep π α a := rfl

/-- The symbol component of `baseIncl π α a` is `CrossedProductZ.incl π α a`. -/
@[simp] lemma sym_baseIncl (a : A) :
    sym π α (baseIncl π α a) = CrossedProductZ.incl π α a := rfl

/-- Composing the symbol quotient with `baseIncl π α` recovers `CrossedProductZ.incl π α`. -/
lemma symHom_comp_baseIncl :
    (symHom π α).comp (baseIncl π α) = CrossedProductZ.incl π α :=
  StarAlgHom.ext fun _ ↦ rfl

/-- Canonical generating isometry $V = (S, U) \in \mathcal{T}(A, \alpha)$. -/
noncomputable def iso : PVToeplitz π α :=
  mk π α (hilbertShift H) (CrossedProductZ.shift π α : CrossedProductZ π α) (by
    rw [pvToeplitzSection_shift, sub_self]; exact zero_mem _)

/-- The operator component of the generating isometry `iso π α` is `hilbertShift H`. -/
@[simp] lemma op_iso : op π α (iso π α) = hilbertShift H := rfl

/-- The symbol component of the generating isometry `iso π α` is `CrossedProductZ.shift π α`. -/
@[simp] lemma sym_iso :
    sym π α (iso π α) = (CrossedProductZ.shift π α : CrossedProductZ π α) := rfl

/-- Isometry relation $V^* V = 1$ for `iso π α`. -/
lemma star_iso_mul_iso : star (iso π α) * iso π α = 1 := by
  apply ext π α
  · exact star_hilbertShift_mul_self H
  · exact Unitary.star_mul_self_of_mem (CrossedProductZ.shift π α).property

/-- Covariance relation $V \iota(a) = \iota(\alpha(a)) V$ in `PVToeplitz π α`. -/
lemma iso_mul_baseIncl (a : A) :
    iso π α * baseIncl π α a = baseIncl π α (α a) * iso π α := by
  apply ext π α
  · exact hilbertShift_mul_twistDiagRep π α a
  · exact CrossedProductZ.shift_mul_incl π α a

/-- Multiplying `baseIncl π α a` by the defect projection $1 - V V^*$ yields the top-left corner
`incl π α (compactTopLeft (toNonUnitalRep π) a)`. -/
lemma baseIncl_mul_proj_eq_compactTopLeft (a : A) :
    baseIncl π α a * (1 - iso π α * star (iso π α)) =
      incl π α (compactTopLeft (toNonUnitalRep π) a) := by
  apply ext π α
  · change twistDiagRep π α a * (1 - hilbertShift H * star (hilbertShift H)) =
      compactVal (toNonUnitalRep π) (compactTopLeft (toNonUnitalRep π) a)
    rw [hilbertShift_mul_star, sub_sub_cancel, compactVal_compactTopLeft]
    change (twistDiagRep π α a).comp ((coordIncl H 0).comp (coordEval H 0)) =
      (coordIncl H 0).comp ((π a).comp (coordEval H 0))
    rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
      ContinuousLinearMap.comp_assoc]
    simp
  · change CrossedProductZ.incl π α a *
      (1 - (CrossedProductZ.shift π α : CrossedProductZ π α) *
        star (CrossedProductZ.shift π α : CrossedProductZ π α)) = 0
    rw [Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property, sub_self, mul_zero]

end PVToeplitz

end PVToeplitzDef

end CStarAlgebra
