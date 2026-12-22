module

public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory

/-!
# Split Exactness for Non-Unital $K_0$ and $K_1$

Proves split exactness for a split short exact sequence of non-unital $C^*$-algebras
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$ with splitting $s : Q \to^{\star} E$
($q \circ s = \mathrm{id}$), constructing canonical retractions on both `NonUnitalK0` and
`NonUnitalK1`, together with reusable algebraic retraction, unitization, and matrix projection
lifting helpers used in the general six-term exact sequence.

## Main declarations

* Algebraic split-exact retraction: `splitExact_exists`, `splitExactRetract`,
  `splitExactRetract_spec`, `splitExactRetract_comp_j`, `splitExactRetract_comp_s`.
* Unitization and matrix projection helpers: `unitization_starMap_fst`,
  `starMap_exact_iff`, `matrix_map_one`, `matrix_map_mul`,
  `matrix_map_conjTranspose`, `isStarProjection_unitary_conj`, `mvN_of_unitary_conj`,
  `k0OfProj_finBlockDiag_zero`, `k0OfProj_finBlockDiag_one`, `mvN_to_twoByTwo_unitary`,
  `orderedK0_eq_implies_padOne_mvN`, `starMap_zero_eq`.
* Split exactness of `NonUnitalK0` and `NonUnitalK1`: `NonUnitalK0.splitExact_injective`,
  `NonUnitalK0.splitExact_ker_eq_range`, `NonUnitalK0.splitExactRetract`,
  `NonUnitalK1.splitExact_injective`, `NonUnitalK1.splitExact_ker_eq_range`,
  `NonUnitalK1.splitExactRetract`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Algebraic Retraction for Split Short Exact Sequences -/

section AlgebraicSplitExact

/-- For a split short exact sequence $0 \to G_1 \xrightarrow{j} G_2 \xrightarrow{q} G_3 \to 0$ of
abelian groups with section $s$, every $y \in G_2$ satisfies $j(x) = y - s(q(y))$ for a unique
$x \in G_1$. -/
lemma splitExact_exists {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] (j : G₁ →+ G₂) (q : G₂ →+ G₃) (s : G₃ →+ G₂)
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ y, q y = 0 ↔ y ∈ Set.range j) (y : G₂) :
    ∃! x : G₁, j x = y - s (q y) := by
  have h0 : q (y - s (q y)) = 0 := by rw [map_sub, hqs, sub_self]
  obtain ⟨x, hx⟩ := (hexact _).mp h0
  exact ⟨x, hx, fun x' hx' ↦ hj (hx'.trans hx.symm)⟩

/-- Purely algebraic retraction for a split short exact sequence of abelian groups. -/
def splitExactRetract {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    (j : G₁ →+ G₂) (q : G₂ →+ G₃) (s : G₃ →+ G₂)
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ y, q y = 0 ↔ y ∈ Set.range j) : G₂ →+ G₁ where
  toFun y := Classical.choose (splitExact_exists j q s hj hqs hexact y)
  map_zero' := by
    apply hj
    have h0 := (Classical.choose_spec (splitExact_exists j q s hj hqs hexact 0)).1
    rw [h0, map_zero, map_zero, map_zero, sub_self]
  map_add' y₁ y₂ := by
    apply hj
    have h12 := (Classical.choose_spec (splitExact_exists j q s hj hqs hexact (y₁ + y₂))).1
    have h1 := (Classical.choose_spec (splitExact_exists j q s hj hqs hexact y₁)).1
    have h2 := (Classical.choose_spec (splitExact_exists j q s hj hqs hexact y₂)).1
    rw [map_add j, h12, h1, h2, map_add q, map_add s]
    abel

/-- Defining identity of `splitExactRetract`: `j (splitExactRetract j q s hj hqs hexact y)`
equals `y - s (q y)`. -/
lemma splitExactRetract_spec {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] {j : G₁ →+ G₂} {q : G₂ →+ G₃} {s : G₃ →+ G₂}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ y, q y = 0 ↔ y ∈ Set.range j) (y : G₂) :
    j (splitExactRetract j q s hj hqs hexact y) = y - s (q y) :=
  (Classical.choose_spec (splitExact_exists j q s hj hqs hexact y)).1

/-- `splitExactRetract` is a left inverse to `j`. -/
@[simp] lemma splitExactRetract_comp_j {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] {j : G₁ →+ G₂} {q : G₂ →+ G₃} {s : G₃ →+ G₂}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ y, q y = 0 ↔ y ∈ Set.range j) (x : G₁) :
    splitExactRetract j q s hj hqs hexact (j x) = x := by
  apply hj
  rw [splitExactRetract_spec, (hexact (j x)).mpr ⟨x, rfl⟩, map_zero, sub_zero]

/-- `splitExactRetract` vanishes on the image of the section `s`. -/
@[simp] lemma splitExactRetract_comp_s {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] {j : G₁ →+ G₂} {q : G₂ →+ G₃} {s : G₃ →+ G₂}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ y, q y = 0 ↔ y ∈ Set.range j) (z : G₃) :
    splitExactRetract j q s hj hqs hexact (s z) = 0 := by
  apply hj
  rw [splitExactRetract_spec, hqs, sub_self, map_zero]

end AlgebraicSplitExact

/-! ### Reusable Matrix Projection & Exactness Helpers -/

section ExactnessHelpers

/-- `Unitization.starMap f` preserves the scalar component `.fst`. -/
lemma unitization_starMap_fst {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (x : Unitization ℂ A) :
    (Unitization.starMap f x).fst = x.fst :=
  Unitization.fst_starMap f x

/-- When $\ker q = \mathrm{range}\, j$, an element $x$ of `Unitization ℂ E` lies in the range
of `Unitization.starMap j` iff `Unitization.starMap q x` is the embedded scalar
`Unitization.inl x.fst`. -/
lemma starMap_exact_iff {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra Q] {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hexact : ∀ e : E, q e = 0 ↔ e ∈ Set.range j) (x : Unitization ℂ E) :
    Unitization.starMap q x = Unitization.inl x.fst ↔ x ∈ Set.range (Unitization.starMap j) := by
  constructor
  · intro hq
    have hsnd : q x.snd = 0 := by
      have h := congrArg (fun z : Unitization ℂ Q ↦ z.snd) hq
      simpa [Unitization.algebraMap_eq_inl] using h
    obtain ⟨a, ha⟩ := (hexact x.snd).mp hsnd
    refine ⟨Unitization.inl x.fst + (a : Unitization ℂ I), ?_⟩
    rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, ha,
      Unitization.algebraMap_eq_inl, Unitization.inl_fst_add_inr_snd_eq]
  · rintro ⟨y, rfl⟩
    have hqj : q.comp j = 0 := by
      ext a; exact (hexact (j a)).mpr ⟨a, rfl⟩
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq y]
    simp only [map_add, Unitization.starMap_inl, Unitization.starMap_inr,
      Unitization.algebraMap_eq_inl, unitization_starMap_fst]
    have h0 : q (j y.snd) = 0 := DFunLike.congr_fun hqj y.snd
    rw [h0, Unitization.inr_zero, add_zero]

/-- Entrywise application of a ring homomorphism preserves the $n \times n$ identity matrix. -/
lemma matrix_map_one {R S : Type*} [Semiring R] [Semiring S] {F : Type*}
    [FunLike F R S] [RingHomClass F R S] (f : F) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

/-- Entrywise application of a non-unital ring homomorphism commutes with matrix
multiplication. -/
lemma matrix_map_mul {R S : Type*} [Semiring R] [Semiring S] {F : Type*}
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) {m n p : ℕ}
    (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin p) R) :
    (X * Y).map f = X.map f * Y.map f :=
  Matrix.map_mul

/-- Entrywise application of a star homomorphism commutes with conjugate transpose. -/
lemma matrix_map_conjTranspose {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    {F : Type*} [FunLike F R S] [StarHomClass F R S]
    (f : F) {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    Mᴴ.map f = (M.map f)ᴴ :=
  Matrix.conjTranspose_map f (map_star f)

/-- Conjugating a matrix star projection $P$ by an isometry $U$ ($U^* U = 1$) yields a star
projection $U P U^*$. -/
lemma isStarProjection_unitary_conj {D : Type*} [CStarAlgebra D] {n : ℕ}
    {U P : Matrix (Fin n) (Fin n) D} (hU1 : Uᴴ * U = 1) (hP : IsStarProjection P) :
    IsStarProjection (U * P * Uᴴ) := by
  have hPct : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
  refine ⟨?_, ?_⟩
  · change (U * P * Uᴴ) * (U * P * Uᴴ) = U * P * Uᴴ
    calc (U * P * Uᴴ) * (U * P * Uᴴ)
        = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hP.isIdempotentElem.eq]
  · change star (U * P * Uᴴ) = U * P * Uᴴ
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hPct]

/-- Conjugating a matrix star projection $P$ by an isometry $U$ ($U^* U = 1$) produces a
Murray–von Neumann equivalent projection $U P U^* \sim P$. -/
lemma mvN_of_unitary_conj {D : Type*} [CStarAlgebra D] {n : ℕ}
    {U P : Matrix (Fin n) (Fin n) D} (hU1 : Uᴴ * U = 1) (hP : IsStarProjection P) :
    StarProjection.MurrayVonNeumannEquiv (U * P * Uᴴ) P := by
  have hPct : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]
  refine ⟨P * Uᴴ, ?_, ?_⟩
  · change (P * Uᴴ)ᴴ * (P * Uᴴ) = U * P * Uᴴ
    calc (P * Uᴴ)ᴴ * (P * Uᴴ) = U * (Pᴴ * P) * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U * P * Uᴴ := by rw [hPct, hP.isIdempotentElem.eq]
  · change (P * Uᴴ) * (P * Uᴴ)ᴴ = P
    calc (P * Uᴴ) * (P * Uᴴ)ᴴ = P * (Uᴴ * U) * Pᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = P := by rw [hU1, Matrix.mul_one, hPct, hP.isIdempotentElem.eq]

/-- Padding a matrix star projection $P$ by an $m \times m$ zero block preserves its class in
`OrderedK0 D`. -/
lemma k0OfProj_finBlockDiag_zero {D : Type*} [CStarAlgebra D] {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) D) (hP : IsStarProjection P) :
    StarProjection.k0OfProj (Matrix.finBlockDiag P (0 : Matrix (Fin m) (Fin m) D))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.zero _)) =
      StarProjection.k0OfProj P hP := by
  change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
    ((StarProjection.MatrixProjection.mk P hP).pad m)) = _
  rw [StarProjection.ProjectionMonoid.mk_pad]; rfl

/-- Padding a matrix star projection $P$ by an $m \times m$ identity block adds the class of
$1_m$ in `OrderedK0 D`. -/
lemma k0OfProj_finBlockDiag_one {D : Type*} [CStarAlgebra D] {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) D) (hP : IsStarProjection P) :
    StarProjection.k0OfProj (Matrix.finBlockDiag P (1 : Matrix (Fin m) (Fin m) D))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.one _)) =
      StarProjection.k0OfProj P hP +
        StarProjection.k0OfProj (1 : Matrix (Fin m) (Fin m) D) (.one _) := by
  change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
    ((StarProjection.MatrixProjection.mk P hP).blockSum
      (StarProjection.MatrixProjection.mk 1 (.one _)))) = _
  rw [StarProjection.ProjectionMonoid.mk_blockSum, map_add]; rfl

/-- Any Murray–von Neumann equivalence $p \sim q$ in $M_m(D)$ lifts to a unitary
$W \in \mathcal{U}(M_{2m}(D))$ conjugating $\mathrm{diag}(p, 0)$ to $\mathrm{diag}(q, 0)$. -/
lemma mvN_to_twoByTwo_unitary {D : Type*} [CStarAlgebra D] {m : ℕ}
    {p q : Matrix (Fin m) (Fin m) D} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : StarProjection.MurrayVonNeumannEquiv p q) :
    ∃ W : Matrix (Fin (m + m)) (Fin (m + m)) D,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      W * Matrix.finBlockDiag p 0 * Wᴴ = Matrix.finBlockDiag q 0 := by
  rcases h with ⟨v, hvp, hvq⟩
  have hvp' : vᴴ * v = p := by simpa [Matrix.star_eq_conjTranspose] using hvp
  have hvq' : v * vᴴ = q := by simpa [Matrix.star_eq_conjTranspose] using hvq
  have hp1_ct : (1 - p)ᴴ = 1 - p := by
    rw [← Matrix.star_eq_conjTranspose, hp.one_sub.isSelfAdjoint.star_eq]
  have hq1_ct : (1 - q)ᴴ = 1 - q := by
    rw [← Matrix.star_eq_conjTranspose, hq.one_sub.isSelfAdjoint.star_eq]
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  have hv_p : v * (1 - p) = 0 := by
    let X : CStarMatrix (Fin m) (Fin m) D := CStarMatrix.ofMatrix (v * (1 - p))
    have hX0 : star X * X = 0 := by
      have hmul_eq : (v * (1 - p))ᴴ * (v * (1 - p)) = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ v (1 - p), hvp',
          hp1_ct]
        have hmul : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
        rw [hmul, Matrix.mul_zero]
      exact CStarMatrix.ext fun i j ↦ congrFun (congrFun hmul_eq i) j
    have hXn : ‖X‖ = 0 := by
      have := CStarRing.norm_star_mul_self (x := X)
      rw [hX0, norm_zero] at this
      nlinarith [norm_nonneg X]
    have hXzero : X = 0 := norm_eq_zero.mp hXn
    exact Matrix.ext fun i j ↦ congrFun (congrFun hXzero i) j
  have hq_v : (1 - q) * v = 0 := by
    let X : CStarMatrix (Fin m) (Fin m) D := CStarMatrix.ofMatrix ((1 - q) * v)
    have hX0 : X * star X = 0 := by
      have hmul_eq : ((1 - q) * v) * ((1 - q) * v)ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc v vᴴ (1 - q)ᴴ, hvq',
          hq1_ct]
        have hmul : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self]
        rw [← Matrix.mul_assoc (1 - q) q (1 - q), hmul, Matrix.zero_mul]
      exact CStarMatrix.ext fun i j ↦ congrFun (congrFun hmul_eq i) j
    have hXn : ‖X‖ = 0 := by
      have := CStarRing.norm_self_mul_star (x := X)
      rw [hX0, norm_zero] at this
      nlinarith [norm_nonneg X]
    have hXzero : X = 0 := norm_eq_zero.mp hXn
    exact Matrix.ext fun i j ↦ congrFun (congrFun hXzero i) j
  have hp_vs : (1 - p) * vᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hv_p
    rwa [Matrix.conjTranspose_mul, hp1_ct, Matrix.conjTranspose_zero] at this
  have hvs_q : vᴴ * (1 - q) = 0 := by
    have := congrArg Matrix.conjTranspose hq_v
    rwa [Matrix.conjTranspose_mul, hq1_ct, Matrix.conjTranspose_zero] at this
  have hvp_eq : v * p = v := by
    have h1 : v - v * p = 0 := by simpa [mul_sub, mul_one] using hv_p
    exact (sub_eq_zero.mp h1).symm
  let W : Matrix (Fin (m + m)) (Fin (m + m)) D :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks v (1 - q) (1 - p) vᴴ)
  have hW_star : Wᴴ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks vᴴ (1 - p) (1 - q) v) := by
    rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hp1_ct, hq1_ct]
  have hreindex_mul (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) D) :
      Matrix.reindex finSumFinEquiv finSumFinEquiv A *
        Matrix.reindex finSumFinEquiv finSumFinEquiv B =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (A * B) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hreindex_one :
      Matrix.reindex finSumFinEquiv finSumFinEquiv (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) D) =
        1 := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  have hbd (X Y : Matrix (Fin m) (Fin m) D) :
      Matrix.finBlockDiag X Y =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y) := by
    refine Matrix.ext fun i j ↦ ?_
    have hcast (k : Fin m) : finSumFinEquiv.symm (Fin.castAdd m k) = Sum.inl k :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    have hnat (k : Fin m) : finSumFinEquiv.symm (Fin.natAdd m k) = Sum.inr k :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
        hcast, hcast, Matrix.fromBlocks_apply₁₁]
    · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
        hcast, hnat, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
        hnat, hcast, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
        hnat, hnat, Matrix.fromBlocks_apply₂₂]
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [hW_star, hreindex_mul, Matrix.fromBlocks_multiply,
      hvp', hp.one_sub.isIdempotentElem.eq, hq.one_sub.isIdempotentElem.eq, hvq',
      hvs_q, hp_vs, hq_v, hv_p, add_zero, add_sub_cancel, sub_add_cancel,
      Matrix.fromBlocks_one, hreindex_one]
  · rw [hW_star, hreindex_mul, Matrix.fromBlocks_multiply,
      hvq', hq.one_sub.isIdempotentElem.eq, hp.one_sub.isIdempotentElem.eq, hvp',
      hv_p, hq_v, hp_vs, hvs_q, add_zero, add_sub_cancel, sub_add_cancel,
      Matrix.fromBlocks_one, hreindex_one]
  · rw [hbd p 0, hbd q 0, hW_star, hreindex_mul, hreindex_mul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hvp_eq, h1, hvq', hv_p]

/-- Equality in `OrderedK0 D` implies Murray–von Neumann equivalence after adding $1_m$. -/
lemma orderedK0_eq_implies_padOne_mvN {D : Type*} [CStarAlgebra D] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) D} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (heq : StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq) :
    ∃ m : ℕ, StarProjection.MurrayVonNeumannEquiv
      (Matrix.finBlockDiag p (1 : Matrix (Fin m) (Fin m) D))
      (Matrix.finBlockDiag q (1 : Matrix (Fin m) (Fin m) D)) := by
  rw [StarProjection.k0OfProj_def, StarProjection.k0OfProj_def,
    StarProjection.toOrderedK0_eq_toOrderedK0_iff] at heq
  rcases heq with ⟨z, hz⟩
  refine StarProjection.ProjectionMonoid.ind (fun Z hZ ↦ ?_) z hz
  let Zc := StarProjection.MatrixProjection.mk (1 - Z.proj) Z.isStarProjection.one_sub
  have hZc : StarProjection.ProjectionMonoid.mk Z + StarProjection.ProjectionMonoid.mk Zc =
      StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin Z.size) (Fin Z.size) D) (.one _) := by
    have hmul : Z.proj * (1 - Z.proj) = 0 := by
      rw [mul_sub, mul_one, Z.isStarProjection.isIdempotentElem.eq, sub_self]
    have hadd := StarProjection.ProjectionMonoid.ofProj_add_of_mul_eq_zero
      Z.isStarProjection Z.isStarProjection.one_sub hmul
    have hsum : Z.proj + (1 - Z.proj) = 1 := add_sub_cancel Z.proj 1
    have h1 : StarProjection.ProjectionMonoid.ofProj (Z.proj + (1 - Z.proj))
        (Z.isStarProjection.add Z.isStarProjection.one_sub hmul) =
        StarProjection.ProjectionMonoid.ofProj
          (1 : Matrix (Fin Z.size) (Fin Z.size) D) (.one _) := by
      simp only [hsum]
    exact hadd.symm.trans h1
  have h1 : StarProjection.ProjectionMonoid.ofProj p hp +
      StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin Z.size) (Fin Z.size) D) (.one _) =
      StarProjection.ProjectionMonoid.ofProj q hq +
      StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin Z.size) (Fin Z.size) D) (.one _) := by
    rw [← hZc, ← add_assoc, ← add_assoc, hZ]
  have hse := StarProjection.ProjectionMonoid.mk_eq_mk_iff.mp h1
  rcases hse with ⟨v, hvp, hvq⟩
  exact ⟨Z.size, v, hvp, hvq⟩

end ExactnessHelpers

/-! ### Split Exactness of `NonUnitalK0` and `NonUnitalK1` -/

section SplitExactness

variable {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra Q]

/-- The unitized map of the zero $*$-homomorphism $I \to Q$ factors as scalar projection
followed by scalar inclusion. -/
lemma starMap_zero_eq :
    Unitization.starMap (0 : I →⋆ₙₐ[ℂ] Q) =
      (StarAlgHom.ofId ℂ (Unitization ℂ Q)).comp (Unitization.fstStarAlgHom ℂ I) := by
  refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
  simp [Unitization.fstStarAlgHom_apply]

/-- **Split exactness of `NonUnitalK0`**: injectivity of `NonUnitalK0.map j`. -/
theorem NonUnitalK0.splitExact_injective {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    Function.Injective (NonUnitalK0.map j) := by
  refine (injective_iff_map_eq_zero (NonUnitalK0.map j)).mpr fun x hx ↦ ?_
  obtain ⟨N, r, _, p, hp, hpfst, hxval⟩ := NonUnitalK0.exists_standard_rep x
  let sr : Matrix (Fin N) (Fin N) (Unitization ℂ I) :=
    (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ I))
  have hsr : IsStarProjection sr :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (StarAlgHom.ofId ℂ (Unitization ℂ I)) (isStarProjection_scalarProjComplex N r)
  have hjeq : StarProjection.k0OfProj (p.map (Unitization.starMap j))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
      StarProjection.k0OfProj (sr.map (Unitization.starMap j))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsr) := by
    have h0 := congrArg NonUnitalK0.val hx
    rw [NonUnitalK0.val_map, NonUnitalK0.val_zero, hxval, map_sub,
      StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
      sub_eq_zero] at h0
    exact h0
  obtain ⟨m, hmv⟩ := orderedK0_eq_implies_padOne_mvN _ _ hjeq
  let P : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I) := Matrix.finBlockDiag p 1
  let S : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I) := Matrix.finBlockDiag sr 1
  have hP : IsStarProjection P :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)
  have hS : IsStarProjection S :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsr (.one _)
  have hmv' : StarProjection.MurrayVonNeumannEquiv
      (P.map (Unitization.starMap j)) (S.map (Unitization.starMap j)) := by
    have hPmap : P.map (Unitization.starMap j) =
        Matrix.finBlockDiag (p.map (Unitization.starMap j)) 1 := by
      rw [Matrix.map_finBlockDiag, matrix_map_one]
    have hSmap : S.map (Unitization.starMap j) =
        Matrix.finBlockDiag (sr.map (Unitization.starMap j)) 1 := by
      rw [Matrix.map_finBlockDiag, matrix_map_one]
    rw [hPmap, hSmap]; exact hmv
  obtain ⟨W, hW1, hW2, hWconj⟩ := mvN_to_twoByTwo_unitary
    (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP)
    (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hS) hmv'
  let sq : Unitization ℂ E →⋆ₐ[ℂ] Unitization ℂ E :=
    (Unitization.starMap s).comp (Unitization.starMap q)
  have hmap_mul_sq (X Y : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
      (Unitization ℂ E)) :
      (X * Y).map sq = X.map sq * Y.map sq := matrix_map_mul sq X Y
  have hS_inl (i k : Fin (N + m)) :
      Unitization.starMap j (S i k) = Unitization.inl (S i k).fst := by
    dsimp only [S]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k)
      (fun i₂ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k) i
    · rw [Matrix.finBlockDiag_castAdd_castAdd]
      simp [sr, Unitization.algebraMap_eq_inl]
    · rw [Matrix.finBlockDiag_castAdd_natAdd]; simp
    · rw [Matrix.finBlockDiag_natAdd_castAdd]; simp
    · rw [Matrix.finBlockDiag_natAdd_natAdd]
      simp only [Matrix.one_apply]
      split_ifs <;> simp [Unitization.inl_one]
  have hsq_PS : (Matrix.finBlockDiag (P.map (Unitization.starMap j))
        (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E))).map sq =
      Matrix.finBlockDiag (S.map (Unitization.starMap j))
        (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E)) := by
    have hqj_entry (y : Unitization ℂ I) :
        sq (Unitization.starMap j y) = Unitization.inl y.fst := by
      have h := (starMap_exact_iff hexact (Unitization.starMap j y)).mpr ⟨y, rfl⟩
      simp only [sq, StarAlgHom.comp_apply, h, Unitization.starMap_inl,
        unitization_starMap_fst, Unitization.algebraMap_eq_inl]
    have hP_fst (i k : Fin (N + m)) : (P i k).fst = (S i k).fst := by
      dsimp only [P, S]
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k)
        (fun i₂ ↦ Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k) i
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
        have h := congrFun (congrFun hpfst i₁) k₁
        simpa [sr, Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl] using h
      · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]
      · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
      · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
      (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
    · simp only [Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd, hqj_entry, hP_fst, hS_inl]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd,
        map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd,
        map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.zero_apply, map_zero]
  have hsq_SS : (Matrix.finBlockDiag (S.map (Unitization.starMap j))
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E))).map sq =
      Matrix.finBlockDiag (S.map (Unitization.starMap j))
        (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E)) := by
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
      (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
    · simp only [Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd, hS_inl, sq,
        ← Unitization.algebraMap_eq_inl, AlgHomClass.commutes]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_natAdd, map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd, map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply, map_zero]
  let W₀ := W.map sq
  have hW₀_1 : W₀ᴴ * W₀ = 1 := by
    rw [← matrix_map_conjTranspose sq W, ← hmap_mul_sq, hW1, matrix_map_one]
  have hW₀_2 : W₀ * W₀ᴴ = 1 := by
    rw [← matrix_map_conjTranspose sq W, ← hmap_mul_sq, hW2, matrix_map_one]
  have hW₀_conj : W₀ * Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 * W₀ᴴ =
      Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 := by
    have h := congrArg (Matrix.map · sq) hWconj
    rw [hmap_mul_sq, hmap_mul_sq, matrix_map_conjTranspose, hsq_PS, hsq_SS] at h
    exact h
  let U := W₀ᴴ * W
  have hU_conj : U * Matrix.finBlockDiag (P.map (Unitization.starMap j)) 0 * Uᴴ =
      Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 := by
    calc U * Matrix.finBlockDiag (P.map (Unitization.starMap j)) 0 * Uᴴ
        = W₀ᴴ * (W * Matrix.finBlockDiag (P.map (Unitization.starMap j)) 0 * Wᴴ) * W₀ := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = W₀ᴴ * (W₀ * Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 * W₀ᴴ) * W₀ := by
          conv_lhs => rw [hWconj, ← hW₀_conj]
      _ = (W₀ᴴ * W₀) * Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 * (W₀ᴴ * W₀) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 := by
          rw [hW₀_1, Matrix.one_mul, Matrix.mul_one]
  have hU_q : ∀ a b, Unitization.starMap q (U a b) = Unitization.inl (U a b).fst := by
    have hq_sq : (Unitization.starMap q).comp sq = Unitization.starMap q := by
      refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun e ↦ ?_)
      change Unitization.starMap q (sq (Unitization.inr e)) =
        Unitization.starMap q (Unitization.inr e)
      simp [sq, hqs]
    have hmap_mul_q : ∀ X Y : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
        (Unitization ℂ E),
        (X * Y).map (Unitization.starMap q) =
          X.map (Unitization.starMap q) * Y.map (Unitization.starMap q) :=
      fun X Y ↦ (RingHom.mapMatrix (Unitization.starMap q).toRingHom).map_mul X Y
    have hU_map_q : U.map (Unitization.starMap q) = 1 := by
      have hW0q : W₀ᴴ.map (Unitization.starMap q) = Wᴴ.map (Unitization.starMap q) :=
        Matrix.ext fun a b ↦ by
          simp only [W₀, Matrix.conjTranspose_apply, Matrix.map_apply, map_star]
          congr 1; exact DFunLike.congr_fun hq_sq (W b a)
      rw [show U = W₀ᴴ * W from rfl, hmap_mul_q, hW0q, ← hmap_mul_q, hW1, matrix_map_one]
    intro a b
    have h := congrFun (congrFun hU_map_q a) b
    have hfst : (U a b).fst = (Unitization.starMap q (U a b)).fst :=
      (unitization_starMap_fst q (U a b)).symm
    rw [Matrix.map_apply] at h
    rw [hfst, h]; simp only [Matrix.one_apply]; split_ifs <;> simp [Unitization.inl_one]
  choose UIFun hUI using fun a b ↦ (starMap_exact_iff hexact (U a b)).mp (hU_q a b)
  let UI : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ I) :=
    Matrix.of UIFun
  have hUI_map : UI.map (Unitization.starMap j) = U := Matrix.ext hUI
  have hmap_mul_j : ∀ X Y : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m)))
      (Unitization ℂ I),
      (X * Y).map (Unitization.starMap j) =
        X.map (Unitization.starMap j) * Y.map (Unitization.starMap j) :=
    fun X Y ↦ (RingHom.mapMatrix (Unitization.starMap j).toRingHom).map_mul X Y
  have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hmat_inj : Function.Injective (Matrix.map · (Unitization.starMap j) :
      Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ I) → _) :=
    fun X Y hXY ↦ Matrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
  have hUI1 : UIᴴ * UI = 1 := by
    apply hmat_inj
    dsimp only
    rw [hmap_mul_j, matrix_map_conjTranspose, hUI_map, matrix_map_one]
    calc Uᴴ * U = Wᴴ * (W₀ * W₀ᴴ) * W := by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW₀_2, Matrix.mul_one, hW1]
  have hUI_conj : UI * Matrix.finBlockDiag P 0 * UIᴴ = Matrix.finBlockDiag S 0 := by
    apply hmat_inj
    dsimp only
    have hz : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I)).map
        (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
    have hP0_map : (Matrix.finBlockDiag P (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)).map
        (Unitization.starMap j) = Matrix.finBlockDiag (P.map (Unitization.starMap j)) 0 := by
      rw [Matrix.map_finBlockDiag, hz]
    have hS0_map : (Matrix.finBlockDiag S (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)).map
        (Unitization.starMap j) = Matrix.finBlockDiag (S.map (Unitization.starMap j)) 0 := by
      rw [Matrix.map_finBlockDiag, hz]
    rw [hmap_mul_j, hmap_mul_j, hUI_map, matrix_map_conjTranspose, hUI_map, hP0_map, hS0_map]
    exact hU_conj
  have hP0 : IsStarProjection (Matrix.finBlockDiag P (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)) :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.zero _)
  have hPS_mvn : StarProjection.MurrayVonNeumannEquiv
      (Matrix.finBlockDiag P (0 : Matrix (Fin (N + m)) (Fin (N + m)) _))
      (Matrix.finBlockDiag S (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)) := by
    rw [← hUI_conj]
    exact (mvN_of_unitary_conj hUI1 hP0).symm
  have hk0_PS : StarProjection.k0OfProj P hP = StarProjection.k0OfProj S hS := by
    have h1 := StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv
      (hp := hP0)
      (hq := StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS (.zero _))
      hPS_mvn
    rwa [k0OfProj_finBlockDiag_zero, k0OfProj_finBlockDiag_zero] at h1
  have hk0_ps : StarProjection.k0OfProj p hp = StarProjection.k0OfProj sr hsr := by
    rw [k0OfProj_finBlockDiag_one p hp, k0OfProj_finBlockDiag_one sr hsr] at hk0_PS
    exact add_right_cancel hk0_PS
  ext
  rw [NonUnitalK0.val_zero, hxval, hk0_ps, sub_self]

/-- **Split exactness of `NonUnitalK0`**: exactness at $E$ ($\ker q_* = \mathrm{range}\, j_*$). -/
theorem NonUnitalK0.splitExact_ker_eq_range {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (y : NonUnitalK0 E) :
    NonUnitalK0.map q y = 0 ↔ y ∈ Set.range (NonUnitalK0.map j) := by
  constructor
  · intro hqy
    obtain ⟨N, r, _, p, hp, _, hyval⟩ := NonUnitalK0.exists_standard_rep y
    let srQ : Matrix (Fin N) (Fin N) (Unitization ℂ Q) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ Q))
    have hsrQ : IsStarProjection srQ :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ Q)) (isStarProjection_scalarProjComplex N r)
    let srE : Matrix (Fin N) (Fin N) (Unitization ℂ E) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ E))
    have hsrE : IsStarProjection srE :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ E)) (isStarProjection_scalarProjComplex N r)
    let srI : Matrix (Fin N) (Fin N) (Unitization ℂ I) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ I))
    have hsrI : IsStarProjection srI :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ I)) (isStarProjection_scalarProjComplex N r)
    have hqeq : StarProjection.k0OfProj (p.map (Unitization.starMap q))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
        StarProjection.k0OfProj srQ hsrQ := by
      have h0 := congrArg NonUnitalK0.val hqy
      rw [NonUnitalK0.val_map, NonUnitalK0.val_zero, hyval, map_sub,
        StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
        sub_eq_zero] at h0
      have hsr_map : srE.map (Unitization.starMap q) = srQ :=
        Matrix.ext fun a b ↦ by
          simp [srE, srQ, Unitization.algebraMap_eq_inl]
      have h0' : StarProjection.k0OfProj (p.map (Unitization.starMap q))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
          StarProjection.k0OfProj (srE.map (Unitization.starMap q))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsrE) := h0
      exact h0'.trans (by simp only [hsr_map])
    obtain ⟨m, hmv⟩ := orderedK0_eq_implies_padOne_mvN _ _ hqeq
    let P : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E) := Matrix.finBlockDiag p 1
    let SE : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E) := Matrix.finBlockDiag srE 1
    let SQ : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ Q) := Matrix.finBlockDiag srQ 1
    let SI : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I) := Matrix.finBlockDiag srI 1
    have hP : IsStarProjection P :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)
    have hSE : IsStarProjection SE :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrE (.one _)
    have hSQ : IsStarProjection SQ :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrQ (.one _)
    have hSI : IsStarProjection SI :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrI (.one _)
    have hmv' : StarProjection.MurrayVonNeumannEquiv (P.map (Unitization.starMap q)) SQ := by
      have hPq : P.map (Unitization.starMap q) =
          Matrix.finBlockDiag (p.map (Unitization.starMap q)) 1 := by
        rw [Matrix.map_finBlockDiag, matrix_map_one]
      rw [hPq]; exact hmv
    obtain ⟨W, hW1, _, hWconj⟩ := mvN_to_twoByTwo_unitary
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) hSQ hmv'
    let U := W.map (Unitization.starMap s)
    have hU1 : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [← matrix_map_conjTranspose (Unitization.starMap s) W,
        ← matrix_map_mul (Unitization.starMap s), hW1, matrix_map_one]
    let P' : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ E) :=
      U * Matrix.finBlockDiag P 0 * Uᴴ
    have hP0 : IsStarProjection
        (Matrix.finBlockDiag P (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)) :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.zero _)
    have hP' : IsStarProjection P' := isStarProjection_unitary_conj hU1 hP0
    have hP'_q : P'.map (Unitization.starMap q) = Matrix.finBlockDiag SQ 0 := by
      have hqs_map : (Unitization.starMap q).comp (Unitization.starMap s) = StarAlgHom.id ℂ _ := by
        refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun z ↦ ?_)
        simp [hqs]
      have hUq : U.map (Unitization.starMap q) = W :=
        Matrix.ext fun a b ↦ DFunLike.congr_fun hqs_map (W a b)
      have hz : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E)).map
          (Unitization.starMap q) = 0 := Matrix.ext fun _ _ ↦ by simp
      rw [show P' = U * Matrix.finBlockDiag P 0 * Uᴴ from rfl,
        matrix_map_mul (Unitization.starMap q), matrix_map_mul (Unitization.starMap q),
        matrix_map_conjTranspose, hUq, Matrix.map_finBlockDiag, hz]
      exact hWconj
    have hP'_lift : ∀ a b, ∃ z : Unitization ℂ I, Unitization.starMap j z = P' a b := fun a b ↦ by
      apply (starMap_exact_iff hexact (P' a b)).mp
      have h := congrFun (congrFun hP'_q a) b
      have hfst : (P' a b).fst = (Unitization.starMap q (P' a b)).fst :=
        (unitization_starMap_fst q (P' a b)).symm
      rw [Matrix.map_apply] at h
      rw [hfst, h]
      refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
        (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
      · rw [Matrix.finBlockDiag_castAdd_castAdd]
        dsimp only [SQ]
        refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁) a₁
        · rw [Matrix.finBlockDiag_castAdd_castAdd]
          simp [srQ, Unitization.algebraMap_eq_inl]
        · rw [Matrix.finBlockDiag_castAdd_natAdd]; simp
        · rw [Matrix.finBlockDiag_natAdd_castAdd]; simp
        · rw [Matrix.finBlockDiag_natAdd_natAdd]
          simp only [Matrix.one_apply]; split_ifs <;> simp [Unitization.inl_one]
      · rw [Matrix.finBlockDiag_castAdd_natAdd]; simp
      · rw [Matrix.finBlockDiag_natAdd_castAdd]; simp
      · rw [Matrix.finBlockDiag_natAdd_natAdd]; simp
    choose PI_raw hPI_eq using hP'_lift
    let PI : Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ I) :=
      Matrix.of PI_raw
    have hPI_map : PI.map (Unitization.starMap j) = P' := Matrix.ext hPI_eq
    have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
    have hmat_inj : Function.Injective (Matrix.map · (Unitization.starMap j) :
        Matrix (Fin ((N + m) + (N + m))) (Fin ((N + m) + (N + m))) (Unitization ℂ I) → _) :=
      fun X Y hXY ↦ Matrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
    have hPI : IsStarProjection PI := by
      refine ⟨hmat_inj ?_, hmat_inj ?_⟩
      · change (PI * PI).map (Unitization.starMap j) = PI.map (Unitization.starMap j)
        rw [matrix_map_mul (Unitization.starMap j), hPI_map, hP'.isIdempotentElem.eq]
      · change (star PI).map (Unitization.starMap j) = PI.map (Unitization.starMap j)
        rw [Matrix.star_eq_conjTranspose, matrix_map_conjTranspose, hPI_map,
          ← Matrix.star_eq_conjTranspose, hP'.isSelfAdjoint.star_eq]
    have hSI0 : IsStarProjection
        (Matrix.finBlockDiag SI (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)) :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSI (.zero _)
    have hPI_fst : PI.map (Unitization.fstStarAlgHom ℂ I) =
        (Matrix.finBlockDiag SI 0).map (Unitization.fstStarAlgHom ℂ I) := by
      refine Matrix.ext fun a b ↦ ?_
      have h1 : (PI a b).fst = (Unitization.starMap q (P' a b)).fst := by
        rw [← hPI_eq a b]; simp only [PI, Matrix.of_apply, unitization_starMap_fst]
      have h2 := congrFun (congrFun hP'_q a) b
      rw [Matrix.map_apply] at h2
      simp only [Matrix.map_apply, Unitization.fstStarAlgHom_apply]
      rw [h1, h2]
      refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
        (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
        dsimp only [SQ, SI]
        refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁) a₁
        · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
          simp [srQ, srI, Unitization.algebraMap_eq_inl]
        · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]; simp
        · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]; simp
        · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]
          simp only [Matrix.one_apply]; split_ifs <;> simp
      · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]; simp
      · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]; simp
      · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]; simp
    let xI : NonUnitalK0 I :=
      ⟨StarProjection.k0OfProj PI hPI - StarProjection.k0OfProj (Matrix.finBlockDiag SI 0) hSI0, by
        change StarProjection.OrderedK0.map (Unitization.fstStarAlgHom ℂ I) _ = 0
        rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
          sub_eq_zero]
        simp only [hPI_fst]⟩
    refine ⟨xI, ?_⟩
    ext
    rw [NonUnitalK0.val_map]
    change StarProjection.OrderedK0.map (Unitization.starMap j)
        (StarProjection.k0OfProj PI hPI - StarProjection.k0OfProj (Matrix.finBlockDiag SI 0) hSI0) =
      y.val
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    have hSI_j : (Matrix.finBlockDiag SI (0 : Matrix (Fin (N + m)) (Fin (N + m)) _)).map
        (Unitization.starMap j) = Matrix.finBlockDiag SE 0 := by
      have hz : (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I)).map
          (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
      have hsr : srI.map (Unitization.starMap j) = srE :=
        Matrix.ext fun a b ↦ by simp [srI, srE, Unitization.algebraMap_eq_inl]
      rw [Matrix.map_finBlockDiag, hz, Matrix.map_finBlockDiag, hsr, matrix_map_one]
    have h1 : StarProjection.k0OfProj (PI.map (Unitization.starMap j))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hPI) =
        StarProjection.k0OfProj P hP := by
      rw [← k0OfProj_finBlockDiag_zero (m := N + m) P hP]
      have hmv1 : StarProjection.MurrayVonNeumannEquiv (PI.map (Unitization.starMap j))
          (Matrix.finBlockDiag P 0) := by
        rw [hPI_map]; exact mvN_of_unitary_conj hU1 hP0
      exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hmv1
    have h2 : StarProjection.k0OfProj ((Matrix.finBlockDiag SI 0).map (Unitization.starMap j))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hSI0) =
        StarProjection.k0OfProj SE hSE := by
      rw [← k0OfProj_finBlockDiag_zero (m := N + m) SE hSE]
      have hmv2 : StarProjection.MurrayVonNeumannEquiv
          ((Matrix.finBlockDiag SI
            (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I))).map
              (Unitization.starMap j))
          (Matrix.finBlockDiag SE
            (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ E))) := by
        rw [hSI_j]
        exact StarProjection.murrayVonNeumannEquiv_refl
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hSE (.zero _))
      exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hmv2
    rw [h1, h2, k0OfProj_finBlockDiag_one p hp, k0OfProj_finBlockDiag_one srE hsrE, hyval]
    abel
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp]
    have h0 : q.comp j = 0 := by ext a; exact (hexact (j a)).mpr ⟨a, rfl⟩
    rw [h0, NonUnitalK0.map_zero_hom, AddMonoidHom.zero_apply]

/-- Canonical retraction $K_0(E) \to_+ K_0(I)$ for a split short exact sequence. -/
def NonUnitalK0.splitExactRetract {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    NonUnitalK0 E →+ NonUnitalK0 I :=
  CStarAlgebra.splitExactRetract (NonUnitalK0.map j) (NonUnitalK0.map q) (NonUnitalK0.map s)
    (NonUnitalK0.splitExact_injective hj hqs hexact)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK0.map_id, AddMonoidHom.id_apply])
    (NonUnitalK0.splitExact_ker_eq_range hj hqs hexact)

/-- **Split exactness of `NonUnitalK1`**: injectivity of `NonUnitalK1.map j`. -/
theorem NonUnitalK1.splitExact_injective {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    Function.Injective (NonUnitalK1.map j) := by
  let _ : PartialOrder (Unitization ℂ I) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ I) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  refine (injective_iff_map_eq_zero (NonUnitalK1.map j)).mpr fun x hx ↦ ?_
  obtain ⟨n, u, hufst, rfl⟩ := NonUnitalK1.exists_unitary_fst_eq_one x
  change K1Group.map (Unitization.starMap j) (k1OfUnitary u) = 0 at hx
  rw [K1Group.map_k1OfUnitary,
    show (0 : K1Group (Unitization ℂ E)) =
      k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) (Unitization ℂ E))) from rfl,
    k1OfUnitary_eq_k1OfUnitary_iff] at hx
  rcases hx with ⟨N, hn, _, hmem⟩
  rw [padOne_one, inv_one, mul_one, ← mapMatrixUnitary_padOne] at hmem
  rcases hmem with ⟨γ⟩
  let uN := padOne hn u
  have huNfst : mapMatrixUnitary N (Unitization.fstStarAlgHom ℂ I) uN = 1 := by
    rw [mapMatrixUnitary_padOne, hufst, padOne_one]
  let sq : Unitization ℂ E →⋆ₐ[ℂ] Unitization ℂ E :=
    (Unitization.starMap s).comp (Unitization.starMap q)
  let δ : unitInterval → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) := fun t ↦
    (mapMatrixUnitary N sq (γ t))⁻¹ * γ t
  have hδ_cont : Continuous δ :=
    ((continuous_mapMatrixUnitary N sq).comp γ.continuous).inv.mul γ.continuous
  have hδ0 : δ 0 = 1 := by simp [δ, γ.source]
  have hqj_id : mapMatrixUnitary N (Unitization.starMap q)
      (mapMatrixUnitary N (Unitization.starMap j) uN) = 1 := by
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    rw [coe_mapMatrixUnitary_apply, coe_mapMatrixUnitary_apply,
      (starMap_exact_iff hexact _).mpr
        ⟨(uN : CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)) a b, rfl⟩]
    have h := congrFun (congrFun (congrArg Subtype.val huNfst) a) b
    simp only [coe_mapMatrixUnitary_apply, Unitization.fstStarAlgHom_apply, OneMemClass.coe_one,
      CStarMatrix.one_apply] at h
    rw [OneMemClass.coe_one, CStarMatrix.one_apply, unitization_starMap_fst, h]
    split_ifs <;> simp [Unitization.inl_one]
  have hδ1 : δ 1 = mapMatrixUnitary N (Unitization.starMap j) uN := by
    simp only [δ, γ.target]
    have hsq1 : mapMatrixUnitary N sq (mapMatrixUnitary N (Unitization.starMap j) uN) = 1 := by
      have h : mapMatrixUnitary N sq (mapMatrixUnitary N (Unitization.starMap j) uN) =
          mapMatrixUnitary N (Unitization.starMap s)
            (mapMatrixUnitary N (Unitization.starMap q)
              (mapMatrixUnitary N (Unitization.starMap j) uN)) :=
        Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl)
      rw [h, hqj_id, map_one]
    rw [hsq1, inv_one, one_mul]
  have hδq : ∀ t, mapMatrixUnitary N (Unitization.starMap q) (δ t) = 1 := fun t ↦ by
    rw [map_mul, map_inv]
    have hqs_map : (Unitization.starMap q).comp sq = Unitization.starMap q := by
      refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun e ↦ ?_)
      simp [sq, hqs]
    have h : mapMatrixUnitary N (Unitization.starMap q) (mapMatrixUnitary N sq (γ t)) =
        mapMatrixUnitary N (Unitization.starMap q) (γ t) :=
      Subtype.ext (CStarMatrix.ext fun _ _ ↦ DFunLike.congr_fun hqs_map _)
    rw [h, inv_mul_cancel]
  have hδ_lift : ∀ t a b, ∃ y : Unitization ℂ I,
      Unitization.starMap j y = (δ t : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b := by
    intro t a b
    apply (starMap_exact_iff hexact _).mp
    have h := congrFun (congrFun (congrArg Subtype.val (hδq t)) a) b
    have hfst : ((δ t : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b).fst =
        (Unitization.starMap q ((δ t : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b)).fst :=
      (unitization_starMap_fst q _).symm
    rw [coe_mapMatrixUnitary_apply, OneMemClass.coe_one, CStarMatrix.one_apply] at h
    rw [hfst, h]; split_ifs <;> simp [Unitization.inl_one]
  choose δI_raw hδI_raw using hδ_lift
  have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hj_iso : Isometry (Unitization.starMap j) := NonUnitalStarAlgHom.isometry _ hj_inj
  let δI : unitInterval → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)) := fun t ↦
    ⟨CStarMatrix.ofMatrix (Matrix.of fun a b ↦ δI_raw t a b), by
      have hmap : matrixMapStarAlgHom N (Unitization.starMap j)
          (CStarMatrix.ofMatrix (Matrix.of fun a b ↦ δI_raw t a b)) = (δ t : _) :=
        CStarMatrix.ext (hδI_raw t)
      have hm_inj : Function.Injective (matrixMapStarAlgHom N (Unitization.starMap j)) :=
        fun X Y hXY ↦ CStarMatrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
      rw [Unitary.mem_iff]
      refine ⟨hm_inj ?_, hm_inj ?_⟩
      · rw [map_mul, map_star, map_one, hmap, (δ t).property.1]
      · rw [map_mul, map_star, map_one, hmap, (δ t).property.2]⟩
  have hδI_map (t : unitInterval) : mapMatrixUnitary N (Unitization.starMap j) (δI t) = δ t :=
    Subtype.ext (CStarMatrix.ext (hδI_raw t))
  have hm_inj_u : Function.Injective (mapMatrixUnitary N (Unitization.starMap j)) :=
    fun a b hab ↦ Subtype.ext <| CStarMatrix.ext fun i k ↦
      hj_inj (congrFun (congrFun (congrArg Subtype.val hab) i) k)
  have hδI_cont : Continuous δI := by
    refine continuous_induced_rng.mpr (CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_))
    rw [hj_iso.isUniformInducing.isInducing.continuous_iff]
    change Continuous fun t ↦ Unitization.starMap j (δI_raw t a b)
    simp_rw [hδI_raw]
    exact (continuous_apply b).comp ((continuous_apply a).comp
      (CStarMatrix.ofMatrixL.symm.continuous.comp (continuous_subtypeVal.comp hδ_cont)))
  have hδI0 : δI 0 = 1 := hm_inj_u (by rw [hδI_map, hδ0, map_one])
  have hδI1 : δI 1 = uN := hm_inj_u (by rw [hδI_map, hδ1])
  have huN_mem : uN ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I))) :=
    ⟨{ toFun := δI, continuous_toFun := hδI_cont, source' := hδI0, target' := hδI1 }⟩
  rw [← k1OfUnitary_padOne hn u]
  exact k1OfUnitary_eq_zero_of_mem_pathComponentOne huN_mem

/-- **Split exactness of `NonUnitalK1`**: exactness at $E$ ($\ker q_* = \mathrm{range}\, j_*$). -/
theorem NonUnitalK1.splitExact_ker_eq_range {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (y : NonUnitalK1 E) :
    NonUnitalK1.map q y = 0 ↔ y ∈ Set.range (NonUnitalK1.map j) := by
  let _ : PartialOrder (Unitization ℂ I) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ I) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  constructor
  · intro hqy
    obtain ⟨n, u, _, rfl⟩ := NonUnitalK1.exists_unitary_fst_eq_one y
    change K1Group.map (Unitization.starMap q) (k1OfUnitary u) = 0 at hqy
    rw [K1Group.map_k1OfUnitary,
      show (0 : K1Group (Unitization ℂ Q)) =
        k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) (Unitization ℂ Q))) from rfl,
      k1OfUnitary_eq_k1OfUnitary_iff] at hqy
    rcases hqy with ⟨N, hn, _, hmem⟩
    rw [padOne_one, inv_one, mul_one, ← mapMatrixUnitary_padOne] at hmem
    let uN := padOne hn u
    let v := mapMatrixUnitary N (Unitization.starMap s)
      (mapMatrixUnitary N (Unitization.starMap q) uN)
    have hv_mem : v ∈ Subgroup.pathComponentOne
        (unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ E))) :=
      mapMatrixUnitary_mem_pathComponentOne N (Unitization.starMap s) hmem
    let w := v⁻¹ * uN
    have hwq : mapMatrixUnitary N (Unitization.starMap q) w = 1 := by
      rw [map_mul, map_inv]
      have hqs_map : (Unitization.starMap q).comp (Unitization.starMap s) = StarAlgHom.id ℂ _ := by
        refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun z ↦ ?_)
        simp [hqs]
      have hvq : mapMatrixUnitary N (Unitization.starMap q) v =
          mapMatrixUnitary N (Unitization.starMap q) uN :=
        Subtype.ext (CStarMatrix.ext fun _ _ ↦ DFunLike.congr_fun hqs_map _)
      rw [hvq, inv_mul_cancel]
    have hw_lift : ∀ a b, ∃ z : Unitization ℂ I,
        Unitization.starMap j z = (w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b := by
      intro a b
      apply (starMap_exact_iff hexact _).mp
      have h := congrFun (congrFun (congrArg Subtype.val hwq) a) b
      have hfst : ((w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b).fst =
          (Unitization.starMap q ((w : CStarMatrix (Fin N) (Fin N) (Unitization ℂ E)) a b)).fst :=
        (unitization_starMap_fst q _).symm
      rw [coe_mapMatrixUnitary_apply, OneMemClass.coe_one, CStarMatrix.one_apply] at h
      rw [hfst, h]; split_ifs <;> simp [Unitization.inl_one]
    choose wI hwI using hw_lift
    have hj_inj : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
    let uI : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)) :=
      ⟨CStarMatrix.ofMatrix (Matrix.of wI), by
        have hmap : matrixMapStarAlgHom N (Unitization.starMap j)
            (CStarMatrix.ofMatrix (Matrix.of wI)) = (w : _) := CStarMatrix.ext hwI
        have hm_inj : Function.Injective (matrixMapStarAlgHom N (Unitization.starMap j)) :=
          fun X Y hXY ↦ CStarMatrix.ext fun a b ↦ hj_inj (congrFun (congrFun hXY a) b)
        rw [Unitary.mem_iff]
        refine ⟨hm_inj ?_, hm_inj ?_⟩
        · rw [map_mul, map_star, map_one, hmap, w.property.1]
        · rw [map_mul, map_star, map_one, hmap, w.property.2]⟩
    refine ⟨k1OfUnitary uI, ?_⟩
    change k1OfUnitary (mapMatrixUnitary N (Unitization.starMap j) uI) = k1OfUnitary u
    have hmap : mapMatrixUnitary N (Unitization.starMap j) uI = w :=
      Subtype.ext (CStarMatrix.ext hwI)
    rw [hmap, show w = v⁻¹ * uN from rfl, k1OfUnitary_mul, k1OfUnitary_inv,
      k1OfUnitary_eq_zero_of_mem_pathComponentOne hv_mem, neg_zero, zero_add,
      show uN = padOne hn u from rfl, k1OfUnitary_padOne]
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp]
    have h0 : q.comp j = 0 := by ext a; exact (hexact (j a)).mpr ⟨a, rfl⟩
    rw [h0, NonUnitalK1.map_zero_hom, AddMonoidHom.zero_apply]

/-- Canonical retraction $K_1(E) \to_+ K_1(I)$ for a split short exact sequence. -/
def NonUnitalK1.splitExactRetract {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] E}
    (hj : Function.Injective j) (hqs : ∀ z, q (s z) = z)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    NonUnitalK1 E →+ NonUnitalK1 I :=
  CStarAlgebra.splitExactRetract (NonUnitalK1.map j) (NonUnitalK1.map q) (NonUnitalK1.map s)
    (NonUnitalK1.splitExact_injective hj hqs hexact)
    (fun z ↦ by
      rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
        show q.comp s = NonUnitalStarAlgHom.id ℂ Q by ext a; exact hqs a,
        NonUnitalK1.map_id, AddMonoidHom.id_apply])
    (NonUnitalK1.splitExact_ker_eq_range hj hqs hexact)

end SplitExactness

end CStarAlgebra
