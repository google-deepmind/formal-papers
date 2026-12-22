module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Presentation.Length

import PaperLib.GroupTheory.FreeGroup.CentralTree

/-!
# Free-Group Word-Length Compatibility, Haagerup's Sphere Inequality, and Kesten's Walk Norm

This module develops three concrete harmonic-analysis pillars on discrete groups and free groups:

1. **Free-group word-length compatibility**: for an arbitrary alphabet $\alpha$, the reduced word
   length `FreeGroup.wordLength` coincides with the group word length `Group.wordLength` with
   respect to both the standard basis `Set.range FreeGroup.of` and its symmetrization
   `Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹`.
2. **Haagerup's spherical convolution and rapid-decay inequalities** (Haagerup, *Invent. Math.* 50,
   1978/79, Lemmas 1.3 and 1.4): for any alphabet $\alpha$ (finite or infinite), spherical
   convolution of a finitely supported function on the $k$-sphere with an $\ell^2$-vector on the
   $m$-sphere vanishes on the $p$-sphere outside the parity/triangle range
   $|k - m| \le p \le k + m$, $2 \mid (k + m - p)$ and satisfies the $\ell^2$-norm bound
   $\|(f * \xi)_p\|_2 \le \|f\|_2 \|\xi\|_2$; summing over spherical decompositions yields
   $\|\lambda(f)\|_{C^*_r(F_\alpha)} \le \sqrt{2} \, (\sum_w |f(w)|^2 (1 + |w|)^4)^{1/2}
   \le 2 \, (\sum_w |f(w)|^2 (1 + |w|)^4)^{1/2}$ for every $f \in \mathbb{C}[F_\alpha]$.
3. **Kesten's exact $C^*_r$-norm on $F_2$ versus finite groups**: the four-step symmetric walk
   $m = \frac{1}{4}(a + a^{-1} + b + b^{-1})$ satisfies $\|\lambda(m)\|_{C^*_r(G)} = 1$ in every
   finite group $G$, whereas on `FreeGroup (Fin 2)` its exact operator norm is
   $\|\lambda(m)\|_{C^*_r(F_2)} = \frac{\sqrt{3}}{2}$.

## Main definitions

* `PaperLib.FreeGroup.ell2SphereProj`: orthogonal coordinate projection onto the $n$-sphere in
  $\ell^2(F_\alpha, \mathbb{C})$.
* `PaperLib.FreeGroup.simpleWalkFinTwo`: the symmetric simple random walk element
  $\frac{1}{4}(a + a^{-1} + b + b^{-1}) \in \mathbb{C}[F_2]$ on `FreeGroup (Fin 2)`.

## Main results

* `PaperLib.Group.symmUnit_union_inv`, `PaperLib.Group.wordLength_union_inv`: invariance of
  `Group.symmUnit` and `Group.wordLength` under adjoining formal inverses.
* `PaperLib.FreeGroup.isSymmetricGeneratingSet_range_of_union_inv`,
  `PaperLib.FreeGroup.wordLength_eq_groupWordLength`,
  `PaperLib.FreeGroup.wordLength_eq_groupWordLength_union_inv`: symmetry/generation of the signed
  free basis and exact agreement between `FreeGroup.wordLength` and `Group.wordLength`.
* `PaperLib.MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar`,
  `PaperLib.MonoidAlgebra.groupAlgebraToLeftRegular_apply`,
  `PaperLib.Group.norm_reducedGroupCStar_fourStepWalk_le_one`,
  `PaperLib.Group.norm_reducedGroupCStar_fourStepWalk_eq_one_of_finite`: operator-norm bridge,
  pointwise left-regular convolution formula, universal $\le 1$ bound, and exact norm $1$ on finite
  groups.
* `PaperLib.FreeGroup.ell2SphereProj_def`, `PaperLib.FreeGroup.ell2SphereProj_apply_of_eq`,
  `PaperLib.FreeGroup.ell2SphereProj_apply_of_ne`,
  `PaperLib.FreeGroup.norm_ell2SphereProj_apply_le`,
  `PaperLib.FreeGroup.sum_norm_sq_ell2SphereProj_le`,
  `PaperLib.FreeGroup.ell2SphereProj_groupAlgebraToLeftRegular_eq_zero`,
  `PaperLib.FreeGroup.norm_ell2SphereProj_groupAlgebraToLeftRegular_le`,
  `PaperLib.FreeGroup.norm_reducedGroupCStar_le_sqrt_two_mul_sqrt_sum`,
  `PaperLib.FreeGroup.norm_reducedGroupCStar_le_two_mul_sqrt_sum`: spherical projection API,
  Bessel's inequality, and Haagerup's spherical and rapid-decay convolution inequalities.
* `PaperLib.FreeGroup.simpleWalkFinTwo_def`,
  `PaperLib.FreeGroup.norm_reducedGroupCStar_simpleWalkFinTwo_le`,
  `PaperLib.FreeGroup.le_norm_reducedGroupCStar_simpleWalkFinTwo`,
  `PaperLib.FreeGroup.norm_reducedGroupCStar_simpleWalkFinTwo`: Kesten's exact operator norm
  $\sqrt{3} / 2$ for the simple random walk on $F_2$.

## References

* U. Haagerup, *An example of a non-nuclear $C^*$-algebra, which has the metric approximation
  property*, Invent. Math. 50 (1978/79), 279–293, doi:10.1007/bf01410082.
* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354,
  doi:10.1090/s0002-9947-1959-0109367-6.
* P. Jolissaint, *Rapidly decreasing functions in reduced $C^*$-algebras of groups*, Trans. Amer.
  Math. Soc. 317 (1990), 167–196, doi:10.2307/2001458.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics, vol. 88, American Mathematical Society, Providence, RI, 2008,
  doi:10.1090/gsm/088.
* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise ENNReal

namespace PaperLib

/-! ### 1. Group Word-Length Symmetrization and Free-Group Word-Length Compatibility -/

namespace Group

section SymmWordLength

variable {G : Type*} [Group G]

/-- Adjoining elementwise inverses to $A \subseteq G$ leaves `Group.symmUnit` unchanged. -/
@[simp, grind =]
theorem symmUnit_union_inv (A : Set G) : Group.symmUnit (A ∪ A⁻¹) = Group.symmUnit A := by
  ext g
  simp only [Group.mem_symmUnit_iff, Set.mem_union, Set.mem_inv, inv_inv]
  tauto

/-- Group word length with respect to $A \cup A^{-1}$ coincides with group word length with
respect to $A$. -/
@[simp, grind =]
theorem wordLength_union_inv (A : Set G) (g : G) :
    Group.wordLength (A ∪ A⁻¹) g = Group.wordLength A g := by
  rw [Group.wordLength_def, Group.wordLength_def, symmUnit_union_inv]

end SymmWordLength

end Group

namespace FreeGroup

section WordLengthCompatibility

private lemma inv_mk_one {α : Type*} (s : α × Bool) :
    (FreeGroup.mk [s])⁻¹ = FreeGroup.mk [(s.1, !s.2)] := by
  simp [FreeGroup.inv_mk, FreeGroup.invRev]

private def genListOfWord {α : Type*} (L : List (α × Bool)) : List (FreeGroup α) :=
  L.map fun p ↦ if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹

private lemma isWordOver_genListOfWord {α : Type*} (L : List (α × Bool)) :
    Monoid.IsWordOver (Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α)))
      (genListOfWord L) (FreeGroup.mk L) := by
  induction L with
  | nil => simp [genListOfWord, FreeGroup.one_eq_mk]
  | cons p tl ih =>
    rcases p with ⟨a, _ | _⟩
    · have hmem : (FreeGroup.of a)⁻¹ ∈
          Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α)) :=
        Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl ⟨a, inv_inv (FreeGroup.of a)⟩))
      have hmul : (FreeGroup.of a)⁻¹ * FreeGroup.mk tl = FreeGroup.mk ((a, false) :: tl) := by
        change (FreeGroup.mk [(a, true)])⁻¹ * FreeGroup.mk tl = _
        rw [inv_mk_one]; rfl
      dsimp only [genListOfWord, List.map_cons, Bool.false_eq_true, ↓reduceIte]
      exact hmul ▸ ih.cons hmem
    · have hmem : FreeGroup.of a ∈
          Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α)) :=
        Group.subset_symmUnit _ ⟨a, rfl⟩
      dsimp only [genListOfWord, List.map_cons, ↓reduceIte]
      exact ih.cons hmem

private lemma length_toWord_le_of_isWordOver {α : Type*} [DecidableEq α]
    {u : List (FreeGroup α)} {x : FreeGroup α}
    (hu : Monoid.IsWordOver (Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α))) u x) :
    x.toWord.length ≤ u.length := by
  induction u generalizing x with
  | nil =>
    rcases Monoid.isWordOver_iff.mp hu with ⟨_, rfl⟩; simp
  | cons s tl ih =>
    rcases Monoid.isWordOver_iff.mp hu with ⟨hmem, rfl⟩
    have htl : Monoid.IsWordOver
        (Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α))) tl tl.prod :=
      ⟨fun z hz ↦ hmem z (List.mem_cons_of_mem s hz), rfl⟩
    have hslen : s.toWord.length ≤ 1 := by
      rcases Group.mem_symmUnit_iff.mp (hmem s List.mem_cons_self) with ⟨a, rfl⟩ | ⟨a, ha⟩ | rfl
      · simp
      · have hs_eq : s = (FreeGroup.of a)⁻¹ := inv_injective (by simpa using ha.symm)
        subst hs_eq; simp
      · simp
    exact (FreeGroup.norm_mul_le s tl.prod).trans
      ((Nat.add_le_add hslen (ih htl)).trans_eq (by simp [Nat.add_comm]))

/-- For any alphabet $\alpha$, the signed generator set
`Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹` is a symmetric generating set of
`FreeGroup α`. -/
theorem isSymmetricGeneratingSet_range_of_union_inv (α : Type*) :
    Group.IsSymmetricGeneratingSet
      (Set.range (FreeGroup.of : α → FreeGroup α) ∪
        (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹) := by
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨by rw [Set.union_inv, inv_inv, Set.union_comm], ?_⟩
  rw [eq_top_iff, ← FreeGroup.closure_range_of α]
  exact Subgroup.closure_mono Set.subset_union_left

/-- On `FreeGroup α`, the reduced word length `FreeGroup.wordLength w` equals the group word length
`Group.wordLength (Set.range FreeGroup.of) w` for every $w \in F_\alpha$. -/
theorem wordLength_eq_groupWordLength {α : Type*} (w : FreeGroup α) :
    FreeGroup.wordLength w =
      Group.wordLength (Set.range (FreeGroup.of : α → FreeGroup α)) w := by
  classical
  rw [FreeGroup.wordLength_def, Group.wordLength_def]
  have hw_word : Monoid.IsWordOver
      (Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α)))
      (genListOfWord w.toWord) w := by
    simpa only [FreeGroup.mk_toWord] using isWordOver_genListOfWord w.toWord
  have hle1 : Monoid.setWordLength
      (Group.symmUnit (Set.range (FreeGroup.of : α → FreeGroup α))) w ≤ w.toWord.length :=
    (Monoid.setWordLength_le_length hw_word).trans_eq (by simp [genListOfWord])
  obtain ⟨u, hu, hulen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hw_word.mem_closure
  exact le_antisymm ((length_toWord_le_of_isWordOver hu).trans_eq hulen) hle1

/-- On `FreeGroup α`, the reduced word length `FreeGroup.wordLength w` equals the group word length
with respect to the symmetric generating set `Set.range FreeGroup.of ∪ (Set.range FreeGroup.of)⁻¹`.
-/
theorem wordLength_eq_groupWordLength_union_inv {α : Type*} (w : FreeGroup α) :
    FreeGroup.wordLength w =
      Group.wordLength
        (Set.range (FreeGroup.of : α → FreeGroup α) ∪
          (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹) w := by
  rw [Group.wordLength_union_inv, wordLength_eq_groupWordLength]

end WordLengthCompatibility

end FreeGroup

/-! ### 2. Left-Regular Convolution Formula and Finite-Group Walk Norm -/

section LpTwoAndFinsetHelpers

private lemma lp2_sum_apply {ι α : Type*} (s : Finset ι) (F : ι → lp (fun _ : α ↦ ℂ) 2) (x : α) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih]

private lemma lp2_sum_norm_sq_le {ι : Type*} (ξ : lp (fun _ : ι ↦ ℂ) 2) (s : Finset ι) :
    ∑ x ∈ s, ‖ξ x‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.sum_rpow_le_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) ξ s

private lemma lp2_norm_le_of_forall_sum_sq_le {ι : Type*} {C : ℝ} (hC : 0 ≤ C)
    {ξ : lp (fun _ : ι ↦ ℂ) 2} (h : ∀ s : Finset ι, ∑ x ∈ s, ‖ξ x‖ ^ 2 ≤ C ^ 2) : ‖ξ‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (p := (2 : ℝ≥0∞)) (by norm_num) hC fun s ↦ ?_
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h s

private lemma lp2_hasSum_norm_sq {ι : Type*} (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun x : ι ↦ ‖ξ x‖ ^ 2) (‖ξ‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) ξ

private lemma memℓp_two_of_norm_le {ι : Type*} {g : ι → ℂ} (ξ : lp (fun _ : ι ↦ ℂ) 2)
    (hg : ∀ x, ‖g x‖ ≤ ‖ξ x‖) : Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (hg x) (by norm_num))
    ((lp.memℓp ξ).summable (by norm_num))

private lemma sum_fiber_image {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (S : Finset α) (p : α → β) (g : α → M) :
    ∑ b ∈ S.image p, ∑ a ∈ S.filter (fun a ↦ p a = b), g a = ∑ a ∈ S, g a := by
  classical
  have hdisj : Set.PairwiseDisjoint (S.image p : Set β) (fun b ↦ S.filter fun a ↦ p a = b) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    exact fun a h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hbi : (S.image p).biUnion (fun b ↦ S.filter fun a ↦ p a = b) = S := by
    ext a; rw [Finset.mem_biUnion]
    exact ⟨fun ⟨_, _, ha⟩ ↦ (Finset.mem_filter.mp ha).1,
      fun ha ↦ ⟨p a, Finset.mem_image_of_mem p ha, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩⟩
  rw [← Finset.sum_biUnion hdisj, hbi]

private lemma norm_sum_sq_le_weight_mul {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, ‖v i‖ ^ 2 / w i := by
  have hle : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, Real.sqrt (w i) * (‖v i‖ / Real.sqrt (w i)) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw i hi)).ne']
  refine ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s _ _)).trans_eq ?_
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi).le
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [div_pow, Real.sq_sqrt (hw i hi).le]

end LpTwoAndFinsetHelpers

section LeftRegularAndFiniteWalk

variable {G : Type*} [Group G]

/-- The operator norm of `PaperLib.groupAlgebraToReducedGroupCStar G f` in $C^*_r(G)$ equals the
operator norm of `PaperLib.groupAlgebraToLeftRegular G f` on $\ell^2(G, \mathbb{C})$. -/
@[grind =]
theorem MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar (f : MonoidAlgebra ℂ G) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G f‖ = ‖PaperLib.groupAlgebraToLeftRegular G f‖ := by
  rw [← PaperLib.coe_groupAlgebraToReducedGroupCStar]; rfl

/-- Pointwise left-regular convolution formula on $\ell^2(G, \mathbb{C})$: for
$f \in \mathbb{C}[G]$ and $\xi \in \ell^2(G, \mathbb{C})$,
$(\lambda(f)\xi)(g) = \sum_{x \in \mathrm{supp}(f)} f(x) \, \xi(x^{-1} g)$. -/
theorem MonoidAlgebra.groupAlgebraToLeftRegular_apply (f : MonoidAlgebra ℂ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (g : G) :
    PaperLib.groupAlgebraToLeftRegular G f ξ g =
      ∑ x ∈ f.coeff.support, f.coeff x * ξ (x⁻¹ * g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  rw [map_sum, _root_.sum_apply, lp2_sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PaperLib.groupAlgebraToLeftRegular_single, _root_.smul_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, PaperLib.leftRegularCLM_apply]

private lemma norm_leftRegularCLM_le_one (g : G) : ‖PaperLib.leftRegularCLM G g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul, PaperLib.norm_leftRegularCLM_apply]

/-- In any group $G$ and for any elements $a, b \in G$, the four-step symmetric walk element
$\frac{1}{4}(a + a^{-1} + b + b^{-1}) \in \mathbb{C}[G]$ has reduced $C^*$-norm at most $1$. -/
theorem Group.norm_reducedGroupCStar_fourStepWalk_le_one (a b : G) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G
        ((1 / 4 : ℂ) •
          (MonoidAlgebra.single a 1 + MonoidAlgebra.single a⁻¹ 1 +
            MonoidAlgebra.single b 1 + MonoidAlgebra.single b⁻¹ 1))‖ ≤ 1 := by
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar, map_smul, map_add, map_add, map_add]
  simp only [PaperLib.groupAlgebraToLeftRegular_single, one_smul]
  rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
  have hsum : ‖PaperLib.leftRegularCLM G a + PaperLib.leftRegularCLM G a⁻¹ +
      PaperLib.leftRegularCLM G b + PaperLib.leftRegularCLM G b⁻¹‖ ≤ 4 := by
    have h12 := norm_add_le (PaperLib.leftRegularCLM G a) (PaperLib.leftRegularCLM G a⁻¹)
    have h123 := norm_add_le (PaperLib.leftRegularCLM G a + PaperLib.leftRegularCLM G a⁻¹)
      (PaperLib.leftRegularCLM G b)
    have h1234 := norm_add_le
      (PaperLib.leftRegularCLM G a + PaperLib.leftRegularCLM G a⁻¹ + PaperLib.leftRegularCLM G b)
      (PaperLib.leftRegularCLM G b⁻¹)
    linarith [norm_leftRegularCLM_le_one a, norm_leftRegularCLM_le_one a⁻¹,
      norm_leftRegularCLM_le_one b, norm_leftRegularCLM_le_one b⁻¹]
  linarith

/-- In any finite group $G$ and for any $a, b \in G$, the four-step symmetric walk element
$\frac{1}{4}(a + a^{-1} + b + b^{-1}) \in \mathbb{C}[G]$ has exact reduced $C^*$-norm $1$. -/
theorem Group.norm_reducedGroupCStar_fourStepWalk_eq_one_of_finite [Finite G] (a b : G) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G
        ((1 / 4 : ℂ) •
          (MonoidAlgebra.single a 1 + MonoidAlgebra.single a⁻¹ 1 +
            MonoidAlgebra.single b 1 + MonoidAlgebra.single b⁻¹ 1))‖ = 1 := by
  refine le_antisymm (Group.norm_reducedGroupCStar_fourStepWalk_le_one a b) ?_
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
  set M := PaperLib.groupAlgebraToLeftRegular G
    ((1 / 4 : ℂ) •
      (MonoidAlgebra.single a 1 + MonoidAlgebra.single a⁻¹ 1 +
        MonoidAlgebra.single b 1 + MonoidAlgebra.single b⁻¹ 1))
  let ξ : lp (fun _ : G ↦ ℂ) 2 :=
    ⟨fun _ ↦ 1, (memℓp_gen_iff (by norm_num)).mpr Summable.of_finite⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr fun h0 ↦
    one_ne_zero (show ξ (1 : G) = 0 by rw [h0]; rfl)
  have hleft : ∀ g : G, PaperLib.leftRegularCLM G g ξ = ξ := fun _ ↦ by ext; rfl
  have hMξ : M ξ = ξ := by
    simp only [M, map_smul, map_add, PaperLib.groupAlgebraToLeftRegular_single, one_smul,
      _root_.smul_apply, _root_.add_apply, hleft]
    ext x
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  exact (le_mul_iff_one_le_left hξ_pos).mp (by simpa only [hMξ] using M.le_opNorm ξ)

end LeftRegularAndFiniteWalk

/-! ### 3. Haagerup's Spherical and Rapid-Decay Inequalities on `FreeGroup α` -/

namespace FreeGroup

open _root_.FreeGroup (card_wordSphereFinset_succ disjoint_wordSphereFinset invRev invRev_length
  inv_mk isReduced_toWord lcp lcp_le_length_left lcp_le_length_right mem_wordBallFinset_iff
  mem_wordSphereFinset_iff mk mk_toWord mul_mk norm_inv_mul_add_two_mul_lcp reduce_singleton
  toWord_injective toWord_inv toWord_mk toWord_mk_mul_eq toWord_mul_eq_take_append_drop
  toWord_one wordBallFinset wordBallFinset_def wordLength_def wordSphereFinset
  wordSphereFinset_zero)

section HaagerupInequality

private noncomputable def sphereIndFun (α : Type*) (n : ℕ) (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2)
    (w : FreeGroup α) : ℂ :=
  if FreeGroup.wordLength w = n then ξ w else 0

private lemma norm_sphereIndFun_le {α : Type*} (n : ℕ) (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2)
    (w : FreeGroup α) : ‖sphereIndFun α n ξ w‖ ≤ ‖ξ w‖ := by
  dsimp only [sphereIndFun]; split_ifs <;> simp

/-- Orthogonal coordinate projection onto the sphere $\{w \in F_\alpha : |w| = n\}$ inside
$\ell^2(F_\alpha, \mathbb{C})$, valid for an arbitrary alphabet $\alpha$. -/
noncomputable def ell2SphereProj (α : Type*) (n : ℕ) :
    lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨sphereIndFun α n ξ, memℓp_two_of_norm_le ξ (norm_sphereIndFun_le n ξ)⟩
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext w
        change sphereIndFun α n (ξ₁ + ξ₂) w = sphereIndFun α n ξ₁ w + sphereIndFun α n ξ₂ w
        dsimp only [sphereIndFun]; split_ifs <;> simp
      map_smul' := fun c ξ ↦ by
        ext w
        change sphereIndFun α n (c • ξ) w = c • sphereIndFun α n ξ w
        dsimp only [sphereIndFun]; split_ifs <;> simp }
    1 fun ξ ↦ by rw [one_mul]; exact lp.norm_mono (by norm_num) (norm_sphereIndFun_le n ξ)

/-- Pointwise definitional formula for `PaperLib.FreeGroup.ell2SphereProj`. -/
theorem ell2SphereProj_def (α : Type*) (n : ℕ) (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2)
    (w : FreeGroup α) :
    ell2SphereProj α n ξ w = if FreeGroup.wordLength w = n then ξ w else 0 := by
  rw [ell2SphereProj]; rfl

@[simp, grind =]
lemma ell2SphereProj_apply_of_eq {α : Type*} {n : ℕ} (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2)
    {w : FreeGroup α} (hw : FreeGroup.wordLength w = n) :
    ell2SphereProj α n ξ w = ξ w := by
  rw [ell2SphereProj_def]; simp only [hw, ↓reduceIte]

@[simp, grind =]
lemma ell2SphereProj_apply_of_ne {α : Type*} {n : ℕ} (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2)
    {w : FreeGroup α} (hw : FreeGroup.wordLength w ≠ n) :
    ell2SphereProj α n ξ w = 0 := by
  rw [ell2SphereProj_def]; simp only [hw, ↓reduceIte]

/-- `PaperLib.FreeGroup.ell2SphereProj` is contractive on $\ell^2(F_\alpha, \mathbb{C})$. -/
theorem norm_ell2SphereProj_apply_le {α : Type*} (n : ℕ) (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    ‖ell2SphereProj α n ξ‖ ≤ ‖ξ‖ :=
  lp.norm_mono (by norm_num) fun w ↦ by rw [ell2SphereProj_def]; split_ifs <;> simp

/-- Bessel's inequality for spherical projections on $\ell^2(F_\alpha, \mathbb{C})$: for any finite
set $M \subseteq \mathbb{N}$, $\sum_{m \in M} \|P_m \xi\|_2^2 \le \|\xi\|_2^2$. -/
theorem sum_norm_sq_ell2SphereProj_le {α : Type*} (M : Finset ℕ)
    (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    ∑ m ∈ M, ‖ell2SphereProj α m ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have hsum : HasSum (fun w : FreeGroup α ↦ ∑ m ∈ M, ‖ell2SphereProj α m ξ w‖ ^ 2)
      (∑ m ∈ M, ‖ell2SphereProj α m ξ‖ ^ 2) :=
    hasSum_sum fun m _ ↦ lp2_hasSum_norm_sq (ell2SphereProj α m ξ)
  refine hasSum_le (fun w ↦ ?_) hsum (lp2_hasSum_norm_sq ξ)
  by_cases hw : FreeGroup.wordLength w ∈ M
  · rw [Finset.sum_eq_single (FreeGroup.wordLength w)]
    · rw [ell2SphereProj_apply_of_eq ξ rfl]
    · exact fun m _ hne ↦ by rw [ell2SphereProj_apply_of_ne ξ hne.symm, norm_zero, sq, mul_zero]
    · exact fun hnot ↦ (hnot hw).elim
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      rw [ell2SphereProj_apply_of_ne ξ (fun heq ↦ hw (heq ▸ hm)), norm_zero, sq, mul_zero]]
    positivity

section TreeCancellationHelpers

variable {α : Type*} [DecidableEq α]

private def wordPrefix (l : ℕ) (x : FreeGroup α) : FreeGroup α := mk (x.toWord.take l)

private def wordDrop (l : ℕ) (x : FreeGroup α) : FreeGroup α := mk (x.toWord.drop l)

private lemma wordPrefix_mul_wordDrop (l : ℕ) (x : FreeGroup α) :
    wordPrefix l x * wordDrop l x = x := by
  rw [wordPrefix, wordDrop, mul_mk, List.take_append_drop, mk_toWord]

private lemma toWord_wordDrop (l : ℕ) (x : FreeGroup α) :
    (wordDrop l x).toWord = x.toWord.drop l := by
  rw [wordDrop, toWord_mk, (isReduced_toWord.infix (List.drop_suffix l x.toWord).isInfix).reduce_eq]

private lemma mul_sphere_cancellation {k m p : ℕ} {x y : FreeGroup α}
    (hx : x.toWord.length = k) (hy : y.toWord.length = m) (hxy : (x * y).toWord.length = p) :
    k - m ≤ p ∧ m - k ≤ p ∧ p ≤ k + m ∧ 2 ∣ (k + m - p) ∧
      lcp x⁻¹ y = (k + m - p) / 2 ∧
      wordPrefix (k - (k + m - p) / 2) x = wordPrefix (k - (k + m - p) / 2) (x * y) := by
  set d := lcp x⁻¹ y
  have hsum : p + 2 * d = k + m := by
    simpa only [inv_inv, FreeGroup.norm, toWord_inv, invRev_length, hx, hy, hxy] using
      norm_inv_mul_add_two_mul_lcp x⁻¹ y
  have hd_k : d ≤ k := by simpa only [toWord_inv, invRev_length, hx] using lcp_le_length_left x⁻¹ y
  have hd_m : d ≤ m := by simpa only [hy] using lcp_le_length_right x⁻¹ y
  have hprod_word : (x * y).toWord = x.toWord.take (k - d) ++ y.toWord.drop d := by
    simpa only [hx] using toWord_mul_eq_take_append_drop x y
  have hd_eq : d = (k + m - p) / 2 := by omega
  refine ⟨by omega, by omega, by omega, ⟨d, by omega⟩, hd_eq, ?_⟩
  rw [← hd_eq, wordPrefix, wordPrefix, hprod_word]
  rw [List.take_left' (by rw [List.length_take, hx, Nat.min_eq_left (Nat.sub_le k d)])]

private lemma inv_mul_no_cancel_injective {r m : ℕ} (hr : r ≤ m) {w₁ w₂ v₁ v₂ : FreeGroup α}
    (hw₁ : w₁.toWord.length = r) (hw₂ : w₂.toWord.length = r)
    (hv₁ : v₁.toWord.length = m - r) (hv₂ : v₂.toWord.length = m - r)
    (hm₁ : (w₁⁻¹ * v₁).toWord.length = m) (heq : w₁⁻¹ * v₁ = w₂⁻¹ * v₂) :
    w₁ = w₂ ∧ v₁ = v₂ := by
  have hm₂ : (w₂⁻¹ * v₂).toWord.length = m := heq ▸ hm₁
  have hlcp₁ : lcp w₁ v₁ = 0 := by
    have h := norm_inv_mul_add_two_mul_lcp w₁ v₁
    simp only [FreeGroup.norm, hm₁, hw₁, hv₁] at h; omega
  have hlcp₂ : lcp w₂ v₂ = 0 := by
    have h := norm_inv_mul_add_two_mul_lcp w₂ v₂
    simp only [FreeGroup.norm, hm₂, hw₂, hv₂] at h; omega
  have hcat₁ : (w₁⁻¹ * v₁).toWord = (w₁⁻¹).toWord ++ v₁.toWord := by
    simpa only [inv_inv, hlcp₁, Nat.sub_zero, List.take_length, List.drop_zero] using
      toWord_mul_eq_take_append_drop w₁⁻¹ v₁
  have hcat₂ : (w₂⁻¹ * v₂).toWord = (w₂⁻¹).toWord ++ v₂.toWord := by
    simpa only [inv_inv, hlcp₂, Nat.sub_zero, List.take_length, List.drop_zero] using
      toWord_mul_eq_take_append_drop w₂⁻¹ v₂
  have hcat_eq : (w₁⁻¹).toWord ++ v₁.toWord = (w₂⁻¹).toWord ++ v₂.toWord := by
    rw [← hcat₁, heq, hcat₂]
  have hlen₁ : (w₁⁻¹).toWord.length = r := by simp [hw₁]
  have hlen₂ : (w₂⁻¹).toWord.length = r := by simp [hw₂]
  have htake := congrArg (List.take r) hcat_eq
  rw [List.take_left' hlen₁, List.take_left' hlen₂] at htake
  have hdrop := congrArg (List.drop r) hcat_eq
  rw [List.drop_left' hlen₁, List.drop_left' hlen₂] at hdrop
  exact ⟨inv_injective (toWord_injective htake), toWord_injective hdrop⟩

end TreeCancellationHelpers

/-- **Haagerup's Spherical Vanishing Lemma**: if $f \in \mathbb{C}[F_\alpha]$ is supported on the
$k$-sphere and $\xi \in \ell^2(F_\alpha, \mathbb{C})$ is supported on the $m$-sphere, then the
$p$-sphere projection of $\lambda(f)\xi$ vanishes whenever $p$ fails
$k - m \le p \wedge m - k \le p \wedge p \le k + m \wedge 2 \mid (k + m - p)$. -/
theorem ell2SphereProj_groupAlgebraToLeftRegular_eq_zero {α : Type*} {k m p : ℕ}
    (hp : ¬ (k - m ≤ p ∧ m - k ≤ p ∧ p ≤ k + m ∧ 2 ∣ (k + m - p)))
    {f : MonoidAlgebra ℂ (FreeGroup α)}
    (hf : ∀ x ∈ f.coeff.support, FreeGroup.wordLength x = k)
    {ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2}
    (hξ : ∀ y : FreeGroup α, FreeGroup.wordLength y ≠ m → ξ y = 0) :
    ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ) = 0 := by
  classical
  ext g; rw [ell2SphereProj_def, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with hg
  · rw [MonoidAlgebra.groupAlgebraToLeftRegular_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hy : FreeGroup.wordLength (x⁻¹ * g) = m
    · exfalso
      have hx_len : x.toWord.length = k := by simpa only [wordLength_def] using hf x hx
      have hy_len : (x⁻¹ * g).toWord.length = m := by simpa only [wordLength_def] using hy
      have hg_len : (x * (x⁻¹ * g)).toWord.length = p := by
        rw [mul_inv_cancel_left]; simpa only [wordLength_def] using hg
      obtain ⟨h1, h2, h3, h4, -, -⟩ := mul_sphere_cancellation hx_len hy_len hg_len
      exact hp ⟨h1, h2, h3, h4⟩
    · rw [hξ _ hy, mul_zero]
  · rfl

/-- **Haagerup's Spherical Convolution Inequality** (Haagerup 1978, Lemma 1.3): for an arbitrary
alphabet $\alpha$, if $f \in \mathbb{C}[F_\alpha]$ is supported on $\{x : |x| = k\}$ and
$\xi \in \ell^2(F_\alpha, \mathbb{C})$ is supported on $\{y : |y| = m\}$, then for every
$p \in \mathbb{N}$,
$\|P_p(\lambda(f)\xi)\|_2 \le (\sum_{x \in \mathrm{supp}(f)} |f(x)|^2)^{1/2} \|\xi\|_2$. -/
theorem norm_ell2SphereProj_groupAlgebraToLeftRegular_le {α : Type*} {k m : ℕ} (p : ℕ)
    {f : MonoidAlgebra ℂ (FreeGroup α)}
    (hf : ∀ x ∈ f.coeff.support, FreeGroup.wordLength x = k)
    {ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2}
    (hξ : ∀ y : FreeGroup α, FreeGroup.wordLength y ≠ m → ξ y = 0) :
    ‖ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ)‖ ≤
      Real.sqrt (∑ x ∈ f.coeff.support, ‖f.coeff x‖ ^ 2) * ‖ξ‖ := by
  classical
  set A := ∑ x ∈ f.coeff.support, ‖f.coeff x‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hp : k - m ≤ p ∧ m - k ≤ p ∧ p ≤ k + m ∧ 2 ∣ (k + m - p)
  · rcases hp with ⟨hkm, hmk, hpkm, hdvd⟩
    set r := (k + m - p) / 2
    have hr_k : r ≤ k := by omega
    have hr_m : r ≤ m := by omega
    have hkr_p : k - r ≤ p := by omega
    refine lp2_norm_le_of_forall_sum_sq_le (by positivity) fun G₀ ↦ ?_
    set G_p := G₀.filter fun g ↦ g.toWord.length = p
    set uOf := wordPrefix (α := α) (k - r)
    set wOf := wordDrop (α := α) (k - r)
    set W₀ : Finset (FreeGroup α) := f.coeff.support.image wOf
    set F_sq : FreeGroup α → ℝ := fun u₀ ↦
      ∑ x ∈ f.coeff.support.filter (fun x ↦ uOf x = u₀), ‖f.coeff x‖ ^ 2
    set Ξ_sq : FreeGroup α → ℝ := fun v₀ ↦
      ∑ w' ∈ W₀.filter (fun w' ↦ (w'⁻¹ * v₀).toWord.length = m), ‖ξ (w'⁻¹ * v₀)‖ ^ 2
    have hF_nn : ∀ u₀, 0 ≤ F_sq u₀ := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hΞ_nn : ∀ v₀, 0 ≤ Ξ_sq v₀ := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_Gp : ∑ g ∈ G₀,
        ‖ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ) g‖ ^ 2 =
        ∑ g ∈ G_p, ‖PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [ell2SphereProj_def, wordLength_def]; split_ifs <;> simp
    have hpt : ∀ g ∈ G_p,
        ‖PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g‖ ^ 2 ≤
          F_sq (uOf g) * Ξ_sq (wOf g) := by
      intro g hg
      have hg_len : g.toWord.length = p := (Finset.mem_filter.mp hg).2
      set S_g := f.coeff.support.filter fun x ↦ (x⁻¹ * g).toWord.length = m
      have hval : PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g =
          ∑ x ∈ S_g, f.coeff x * ξ (x⁻¹ * g) := by
        rw [MonoidAlgebra.groupAlgebraToLeftRegular_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hlen
        · rfl
        · rw [hξ _ (by simpa only [wordLength_def] using hlen), mul_zero]
      have hcs : ‖PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g‖ ^ 2 ≤
          (∑ x ∈ S_g, ‖f.coeff x‖ ^ 2) * (∑ x ∈ S_g, ‖ξ (x⁻¹ * g)‖ ^ 2) := by
        rw [hval]
        have hle : ‖∑ x ∈ S_g, f.coeff x * ξ (x⁻¹ * g)‖ ≤
            ∑ x ∈ S_g, ‖f.coeff x‖ * ‖ξ (x⁻¹ * g)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq S_g _ _)
      have hSg_prop : ∀ x ∈ S_g,
          uOf x = uOf g ∧ x⁻¹ * g = (wOf x)⁻¹ * wOf g ∧
            wOf x ∈ W₀.filter (fun w' ↦ (w'⁻¹ * wOf g).toWord.length = m) := by
        intro x hx
        obtain ⟨hxf, hxinv_m⟩ := Finset.mem_filter.mp hx
        have hx_k : x.toWord.length = k := by simpa only [wordLength_def] using hf x hxf
        have hprod_p : (x * (x⁻¹ * g)).toWord.length = p := by
          simpa [mul_inv_cancel_left] using hg_len
        obtain ⟨-, -, -, -, -, hpref⟩ := mul_sphere_cancellation hx_k hxinv_m hprod_p
        rw [mul_inv_cancel_left] at hpref
        have hu_eq : uOf x = uOf g := hpref
        have hx_eq : x = uOf g * wOf x := by
          rw [← hu_eq]; exact (wordPrefix_mul_wordDrop (k - r) x).symm
        have hg_eq : g = uOf g * wOf g := (wordPrefix_mul_wordDrop (k - r) g).symm
        have hy_eq : x⁻¹ * g = (wOf x)⁻¹ * wOf g :=
          calc x⁻¹ * g = (uOf g * wOf x)⁻¹ * (uOf g * wOf g) := congrArg₂ (·⁻¹ * ·) hx_eq hg_eq
            _ = (wOf x)⁻¹ * wOf g := by simp [mul_assoc]
        exact ⟨hpref, hy_eq,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem wOf hxf, hy_eq ▸ hxinv_m⟩⟩
      have hfactor₁ : ∑ x ∈ S_g, ‖f.coeff x‖ ^ 2 ≤ F_sq (uOf g) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (hSg_prop x hx).1⟩)
          (fun _ _ _ ↦ sq_nonneg _)
      have hfactor₂ : ∑ x ∈ S_g, ‖ξ (x⁻¹ * g)‖ ^ 2 ≤ Ξ_sq (wOf g) := by
        have hinj : Set.InjOn wOf S_g := fun x₁ hx₁ x₂ hx₂ hw_eq ↦ by
          have h1 : uOf x₁ * wOf x₁ = x₁ := wordPrefix_mul_wordDrop (k - r) x₁
          have h2 : uOf x₂ * wOf x₂ = x₂ := wordPrefix_mul_wordDrop (k - r) x₂
          rw [← h1, ← h2, (hSg_prop x₁ hx₁).1, (hSg_prop x₂ hx₂).1, hw_eq]
        calc
          ∑ x ∈ S_g, ‖ξ (x⁻¹ * g)‖ ^ 2
              = ∑ x ∈ S_g, (fun w' ↦ ‖ξ (w'⁻¹ * wOf g)‖ ^ 2) (wOf x) :=
                Finset.sum_congr rfl fun x hx ↦ by dsimp only; rw [(hSg_prop x hx).2.1]
          _ = ∑ w' ∈ S_g.image wOf, ‖ξ (w'⁻¹ * wOf g)‖ ^ 2 :=
                (Finset.sum_image (f := fun w' ↦ ‖ξ (w'⁻¹ * wOf g)‖ ^ 2) hinj).symm
          _ ≤ Ξ_sq (wOf g) := Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ hw' ↦ let ⟨x, hx, hwx⟩ := Finset.mem_image.mp hw'; hwx ▸ (hSg_prop x hx).2.2)
                (fun _ _ _ ↦ sq_nonneg _)
      exact hcs.trans (mul_le_mul hfactor₁ hfactor₂
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hF_nn _))
    set U₀ : Finset (FreeGroup α) := G_p.image uOf
    set V₀ : Finset (FreeGroup α) := G_p.image wOf
    have hprod_le : ∑ g ∈ G_p, F_sq (uOf g) * Ξ_sq (wOf g) ≤
        (∑ u₀ ∈ U₀, F_sq u₀) * (∑ v₀ ∈ V₀, Ξ_sq v₀) := by
      have hinj : Set.InjOn (fun g ↦ (uOf g, wOf g)) G_p := fun g₁ _ g₂ _ huv ↦ by
        have h1 : uOf g₁ * wOf g₁ = g₁ := wordPrefix_mul_wordDrop (k - r) g₁
        have h2 : uOf g₂ * wOf g₂ = g₂ := wordPrefix_mul_wordDrop (k - r) g₂
        rw [← h1, ← h2, (Prod.mk.inj huv).1, (Prod.mk.inj huv).2]
      calc
        ∑ g ∈ G_p, F_sq (uOf g) * Ξ_sq (wOf g)
            = ∑ uv ∈ G_p.image (fun g ↦ (uOf g, wOf g)), F_sq uv.1 * Ξ_sq uv.2 :=
              (Finset.sum_image (f := fun uv : FreeGroup α × FreeGroup α ↦ F_sq uv.1 * Ξ_sq uv.2)
                hinj).symm
        _ ≤ ∑ uv ∈ U₀ ×ˢ V₀, F_sq uv.1 * Ξ_sq uv.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ huv ↦ let ⟨g, hg, hguv⟩ := Finset.mem_image.mp huv
                  hguv ▸ Finset.mem_product.mpr
                    ⟨Finset.mem_image_of_mem uOf hg, Finset.mem_image_of_mem wOf hg⟩)
                (fun uv _ _ ↦ mul_nonneg (hF_nn uv.1) (hΞ_nn uv.2))
        _ = (∑ u₀ ∈ U₀, F_sq u₀) * (∑ v₀ ∈ V₀, Ξ_sq v₀) := by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u₀ _ ↦ by dsimp only; rw [← Finset.mul_sum]
    have hU_le : ∑ u₀ ∈ U₀, F_sq u₀ ≤ A := by
      calc ∑ u₀ ∈ U₀, F_sq u₀
          ≤ ∑ u₀ ∈ U₀ ∪ f.coeff.support.image uOf, F_sq u₀ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u₀ _ _ ↦ hF_nn u₀)
        _ = ∑ u₀ ∈ f.coeff.support.image uOf, F_sq u₀ := by
            refine (Finset.sum_subset Finset.subset_union_right fun u₀ _ hu₀ ↦ ?_).symm
            dsimp only [F_sq]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            exact (hu₀ ((Finset.mem_filter.mp hx).2 ▸
              Finset.mem_image_of_mem uOf (Finset.mem_filter.mp hx).1)).elim
        _ = A := sum_fiber_image f.coeff.support uOf (fun x ↦ ‖f.coeff x‖ ^ 2)
    have hV_le : ∑ v₀ ∈ V₀, Ξ_sq v₀ ≤ ‖ξ‖ ^ 2 := by
      set P_vw := (V₀ ×ˢ W₀).filter fun vw ↦ (vw.2⁻¹ * vw.1).toWord.length = m
      have hsum_P : ∑ v₀ ∈ V₀, Ξ_sq v₀ = ∑ vw ∈ P_vw, ‖ξ (vw.2⁻¹ * vw.1)‖ ^ 2 := by
        dsimp only [Ξ_sq, P_vw]
        rw [Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      have hinj_y : Set.InjOn (fun vw : FreeGroup α × FreeGroup α ↦ vw.2⁻¹ * vw.1) P_vw := by
        rintro ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ heq
        obtain ⟨hvw₁, hm₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hvw₂, _⟩ := Finset.mem_filter.mp h₂
        have hv_len : ∀ {v}, v ∈ V₀ → v.toWord.length = m - r := fun hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
          rw [toWord_wordDrop, List.length_drop, (Finset.mem_filter.mp hg).2]; omega
        have hw_len : ∀ {w}, w ∈ W₀ → w.toWord.length = r := fun hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          have hxk : x.toWord.length = k := by simpa only [wordLength_def] using hf x hx
          rw [toWord_wordDrop, List.length_drop, hxk]; omega
        obtain ⟨hw_eq, hv_eq⟩ := inv_mul_no_cancel_injective hr_m
          (hw_len (Finset.mem_product.mp hvw₁).2) (hw_len (Finset.mem_product.mp hvw₂).2)
          (hv_len (Finset.mem_product.mp hvw₁).1) (hv_len (Finset.mem_product.mp hvw₂).1) hm₁ heq
        exact Prod.ext hv_eq hw_eq
      rw [hsum_P, ← Finset.sum_image (f := fun y ↦ ‖ξ y‖ ^ 2) hinj_y]
      exact lp2_sum_norm_sq_le ξ _
    calc
      ∑ g ∈ G₀,
          ‖ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ) g‖ ^ 2
          ≤ (∑ u₀ ∈ U₀, F_sq u₀) * (∑ v₀ ∈ V₀, Ξ_sq v₀) :=
            hsum_Gp ▸ (Finset.sum_le_sum hpt).trans hprod_le
      _ ≤ A * ‖ξ‖ ^ 2 := mul_le_mul hU_le hV_le (Finset.sum_nonneg fun _ _ ↦ hΞ_nn _) hA_nn
      _ = (Real.sqrt A * ‖ξ‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA_nn]
  · rw [ell2SphereProj_groupAlgebraToLeftRegular_eq_zero hp hf hξ, norm_zero]; positivity

private lemma sum_inv_add_one_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.range M, ((1 + (k : ℝ))⁻¹) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', show ((1 + ((0 : ℕ) : ℝ))⁻¹) ^ 2 = 1 by norm_num]
    have htelescope : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((m : ℝ) + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hterm : ∀ k ∈ Finset.range n,
        ((1 + ((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 ≤ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      intro k _
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiff : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by field_simp; ring
      have hlhs : ((1 + ((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 = 1 / ((k : ℝ) + 2) ^ 2 := by
        field_simp; push_cast; ring
      rw [hlhs, hdiff]
      exact one_div_le_one_div_of_le (mul_pos hk1 hk2) (by nlinarith)
    have hsum_le := (Finset.sum_le_sum hterm).trans_eq (htelescope n)
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

private noncomputable def groupAlgebraSphereSlice {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) (k : ℕ) : MonoidAlgebra ℂ (FreeGroup α) :=
  ∑ w ∈ f.coeff.support.filter (fun w ↦ FreeGroup.wordLength w = k),
    MonoidAlgebra.single w (f.coeff w)

private lemma coeff_groupAlgebraSphereSlice {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) (k : ℕ) (w : FreeGroup α) :
    (groupAlgebraSphereSlice f k).coeff w =
      if FreeGroup.wordLength w = k then f.coeff w else 0 := by
  classical
  rw [groupAlgebraSphereSlice, MonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ x : FreeGroup α,
      (MonoidAlgebra.single x (f.coeff x)).coeff w = if x = w then f.coeff x else 0 := fun x ↦ by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  simp_rw [hterm]
  split_ifs with hwk
  · by_cases hmem : w ∈ f.coeff.support
    · rw [Finset.sum_eq_single w]
      · simp
      · exact fun x _ hxw ↦ by simp only [hxw, ↓reduceIte]
      · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨hmem, hwk⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x ≠ w := fun hxw ↦ hmem (hxw ▸ (Finset.mem_filter.mp hx).1)
      simp only [hne, ↓reduceIte]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x ≠ w := fun hxw ↦ hwk (hxw ▸ (Finset.mem_filter.mp hx).2)
    simp only [hne, ↓reduceIte]

private lemma support_groupAlgebraSphereSlice {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) (k : ℕ) :
    (groupAlgebraSphereSlice f k).coeff.support =
      f.coeff.support.filter (fun w ↦ FreeGroup.wordLength w = k) := by
  ext w
  rw [Finsupp.mem_support_iff, coeff_groupAlgebraSphereSlice, Finset.mem_filter,
    Finsupp.mem_support_iff]
  split_ifs with hwk <;> simp [hwk]

private lemma sum_groupAlgebraSphereSlice {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) :
    ∑ k ∈ Finset.range (f.coeff.support.sup FreeGroup.wordLength + 1),
      groupAlgebraSphereSlice f k = f := by
  ext w
  rw [MonoidAlgebra.coeff_sum, sum_apply]
  simp_rw [coeff_groupAlgebraSphereSlice]
  by_cases hmem : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeGroup.wordLength w)]
    · simp
    · exact fun k _ hne ↦ by simp only [hne.symm, ↓reduceIte]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.wordLength) hmem)))).elim
  · simp [Finsupp.notMem_support_iff.mp hmem]

private lemma groupAlgebraToLeftRegular_sphere_expand {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α))
    (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2) {p : ℕ} {g : FreeGroup α}
    (hg : FreeGroup.wordLength g = p) :
    PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g =
      ∑ k ∈ Finset.range (f.coeff.support.sup FreeGroup.wordLength + 1),
        ∑ j ∈ Finset.range (min k p + 1),
          ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α)
            (groupAlgebraSphereSlice f k) (ell2SphereProj α (p + k - 2 * j) ξ)) g := by
  classical
  have h1 : PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ g =
      ∑ k ∈ Finset.range (f.coeff.support.sup FreeGroup.wordLength + 1),
        PaperLib.groupAlgebraToLeftRegular (FreeGroup α) (groupAlgebraSphereSlice f k) ξ g := by
    conv_lhs => rw [← sum_groupAlgebraSphereSlice f]
    rw [map_sum, sum_apply, lp2_sum_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : ∑ j ∈ Finset.range (min k p + 1),
      ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α)
        (groupAlgebraSphereSlice f k) (ell2SphereProj α (p + k - 2 * j) ξ)) g =
      ∑ j ∈ Finset.range (min k p + 1),
        PaperLib.groupAlgebraToLeftRegular (FreeGroup α) (groupAlgebraSphereSlice f k)
          (ell2SphereProj α (p + k - 2 * j) ξ) g :=
    Finset.sum_congr rfl fun _ _ ↦ ell2SphereProj_apply_of_eq _ hg
  rw [h2, MonoidAlgebra.groupAlgebraToLeftRegular_apply]
  simp_rw [MonoidAlgebra.groupAlgebraToLeftRegular_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hx_k : x.toWord.length = k := by
    rw [support_groupAlgebraSphereSlice] at hx
    simpa only [wordLength_def] using (Finset.mem_filter.mp hx).2
  have hg_p : g.toWord.length = p := by simpa only [wordLength_def] using hg
  set m₀ := (x⁻¹ * g).toWord.length
  have hprod_p : (x * (x⁻¹ * g)).toWord.length = p := by simpa [mul_inv_cancel_left] using hg_p
  set d := lcp x⁻¹ (x⁻¹ * g)
  have hsum_d : p + 2 * d = k + m₀ := by
    simpa only [inv_inv, FreeGroup.norm, toWord_inv, invRev_length, hx_k, hprod_p] using
      norm_inv_mul_add_two_mul_lcp x⁻¹ (x⁻¹ * g)
  have hd_k : d ≤ k := by
    simpa only [toWord_inv, invRev_length, hx_k] using lcp_le_length_left x⁻¹ (x⁻¹ * g)
  have hd_m₀ : d ≤ m₀ := lcp_le_length_right x⁻¹ (x⁻¹ * g)
  set j₀ := k - d
  have hj₀_mem : j₀ ∈ Finset.range (min k p + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (Nat.sub_le k d) (by omega)))
  symm; rw [Finset.sum_eq_single j₀]
  · exact ell2SphereProj_apply_of_eq ξ (by rw [wordLength_def]; change m₀ = _; omega)
  · intro j hj hj_ne
    have hj_lt := Finset.mem_range.mp hj
    exact ell2SphereProj_apply_of_ne ξ (by rw [wordLength_def]; change m₀ ≠ _; omega)
  · exact fun hnot ↦ (hnot hj₀_mem).elim

/-- **Haagerup's Rapid-Decay Inequality** (sharp $\sqrt{2}$ form, Haagerup 1978, Lemma 1.4): for
any alphabet $\alpha$ and any $f \in \mathbb{C}[F_\alpha]$,
$\|\lambda(f)\|_{C^*_r(F_\alpha)} \le \sqrt{2} \,
(\sum_{w \in \mathrm{supp}(f)} |f(w)|^2 (1 + |w|)^4)^{1/2}$. -/
theorem norm_reducedGroupCStar_le_sqrt_two_mul_sqrt_sum {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (FreeGroup α) f‖ ≤
      Real.sqrt 2 * Real.sqrt
        (∑ w ∈ f.coeff.support, ‖f.coeff w‖ ^ 2 * (1 + (FreeGroup.wordLength w : ℝ)) ^ 4) := by
  classical
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
  set S_norm := ∑ w ∈ f.coeff.support, ‖f.coeff w‖ ^ 2 * (1 + (FreeGroup.wordLength w : ℝ)) ^ 4
  have hS_nn : 0 ≤ S_norm := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  set η := PaperLib.groupAlgebraToLeftRegular (FreeGroup α) f ξ
  refine lp2_norm_le_of_forall_sum_sq_le (by positivity) fun G₀ ↦ ?_
  set N := f.coeff.support.sup FreeGroup.wordLength
  set fSlice : ℕ → MonoidAlgebra ℂ (FreeGroup α) := groupAlgebraSphereSlice f
  set ξSlice : ℕ → lp (fun _ : FreeGroup α ↦ ℂ) 2 := fun m ↦ ell2SphereProj α m ξ
  set ηPiece : ℕ → ℕ → ℕ → lp (fun _ : FreeGroup α ↦ ℂ) 2 := fun k m p ↦
    ell2SphereProj α p (PaperLib.groupAlgebraToLeftRegular (FreeGroup α) (fSlice k) (ξSlice m))
  set aSq : ℕ → ℝ := fun k ↦
    ∑ w ∈ f.coeff.support.filter (fun w ↦ FreeGroup.wordLength w = k), ‖f.coeff w‖ ^ 2
  have haSq_nn : ∀ k, 0 ≤ aSq k := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfSlice_supp : ∀ k x, x ∈ (fSlice k).coeff.support → FreeGroup.wordLength x = k := by
    intro k x hx; rw [support_groupAlgebraSphereSlice] at hx; exact (Finset.mem_filter.mp hx).2
  have hfSlice_norm : ∀ k, ∑ x ∈ (fSlice k).coeff.support, ‖(fSlice k).coeff x‖ ^ 2 = aSq k := by
    intro k; rw [support_groupAlgebraSphereSlice]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [coeff_groupAlgebraSphereSlice]; simp only [(Finset.mem_filter.mp hw).2, ↓reduceIte]
  have hS_decomp : ∑ k ∈ Finset.range (N + 1), aSq k * (1 + (k : ℝ)) ^ 4 = S_norm := by
    have hsub : f.coeff.support.image FreeGroup.wordLength ⊆ Finset.range (N + 1) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.wordLength) hw))
    have hzero : ∀ k ∈ Finset.range (N + 1), k ∉ f.coeff.support.image FreeGroup.wordLength →
        aSq k * (1 + (k : ℝ)) ^ 4 = 0 := fun k _ hk ↦ by
      suffices aSq k = 0 by rw [this, zero_mul]
      exact Finset.sum_eq_zero fun w hw ↦
        (hk ((Finset.mem_filter.mp hw).2 ▸
          Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1)).elim
    rw [← Finset.sum_subset hsub hzero]
    calc ∑ k ∈ f.coeff.support.image FreeGroup.wordLength, aSq k * (1 + (k : ℝ)) ^ 4
        = ∑ k ∈ f.coeff.support.image FreeGroup.wordLength,
            ∑ w ∈ f.coeff.support.filter (fun w ↦ FreeGroup.wordLength w = k),
              ‖f.coeff w‖ ^ 2 * (1 + (FreeGroup.wordLength w : ℝ)) ^ 4 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
      _ = S_norm := sum_fiber_image f.coeff.support FreeGroup.wordLength _
  have hpt_bound : ∀ (p : ℕ) (g : FreeGroup α), FreeGroup.wordLength g = p →
      ‖η g‖ ^ 2 ≤ 2 * ∑ k ∈ Finset.range (N + 1),
        (1 + (k : ℝ)) ^ 3 * ∑ j ∈ Finset.range (min k p + 1),
          ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 := by
    intro p g hg; rw [groupAlgebraToLeftRegular_sphere_expand f ξ hg]
    have hcs_k := norm_sum_sq_le_weight_mul (Finset.range (N + 1))
      (fun k ↦ ∑ j ∈ Finset.range (min k p + 1), ηPiece k (p + k - 2 * j) p g)
      (fun k ↦ ((1 + (k : ℝ))⁻¹) ^ 2) (fun k _ ↦ by positivity)
    refine (hcs_k.trans (mul_le_mul_of_nonneg_right (sum_inv_add_one_sq_le_two (N + 1))
      (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) zero_le_two)
    have hdiv : ‖∑ j ∈ Finset.range (min k p + 1), ηPiece k (p + k - 2 * j) p g‖ ^ 2 /
        (((1 + (k : ℝ))⁻¹) ^ 2) =
        (1 + (k : ℝ)) ^ 2 *
          ‖∑ j ∈ Finset.range (min k p + 1), ηPiece k (p + k - 2 * j) p g‖ ^ 2 := by
      have hk0 : (1 + (k : ℝ)) ≠ 0 := by positivity
      field_simp [hk0]
    have hcs_j := norm_sum_sq_le_weight_mul (Finset.range (min k p + 1))
      (fun j ↦ ηPiece k (p + k - 2 * j) p g) (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_one] at hcs_j
    have hmin_le : ((min k p + 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) := by
      have hle : ((min k p + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (min_le_left k p) 1
      linarith [show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring]
    rw [hdiv]
    calc (1 + (k : ℝ)) ^ 2 * ‖∑ j ∈ Finset.range (min k p + 1), ηPiece k (p + k - 2 * j) p g‖ ^ 2
        ≤ (1 + (k : ℝ)) ^ 2 * ((1 + (k : ℝ)) *
            ∑ j ∈ Finset.range (min k p + 1), ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hcs_j.trans (mul_le_mul_of_nonneg_right hmin_le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
      _ = (1 + (k : ℝ)) ^ 3 *
            ∑ j ∈ Finset.range (min k p + 1), ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 := by ring
  set P : Finset ℕ := G₀.image FreeGroup.wordLength
  have hk_inner : ∀ k : ℕ,
      ∑ p ∈ P, ∑ j ∈ Finset.range (min k p + 1),
        ∑ g ∈ G₀.filter (fun g ↦ FreeGroup.wordLength g = p),
          ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 ≤
        (1 + (k : ℝ)) * aSq k * ‖ξ‖ ^ 2 := by
    intro k
    have hstep₁ : ∑ p ∈ P, ∑ j ∈ Finset.range (min k p + 1),
        ∑ g ∈ G₀.filter (fun g ↦ FreeGroup.wordLength g = p),
          ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 ≤
        ∑ p ∈ P, ∑ j ∈ Finset.range (min k p + 1), aSq k * ‖ξSlice (p + k - 2 * j)‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hl13 := norm_ell2SphereProj_groupAlgebraToLeftRegular_le
        (m := p + k - 2 * j) p (hfSlice_supp k) (ξ := ξSlice (p + k - 2 * j))
        (fun _ hy ↦ ell2SphereProj_apply_of_ne ξ hy)
      rw [hfSlice_norm k] at hl13
      exact (lp2_sum_norm_sq_le _ _).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hl13 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (haSq_nn k)]))
    have hswap_pj : ∑ p ∈ P, ∑ j ∈ Finset.range (min k p + 1),
        aSq k * ‖ξSlice (p + k - 2 * j)‖ ^ 2 =
        ∑ j ∈ Finset.range (k + 1), ∑ p ∈ P.filter (fun p ↦ j ≤ p),
          aSq k * ‖ξSlice (p + k - 2 * j)‖ ^ 2 := by
      have hlhs : ∀ p ∈ P, Finset.range (min k p + 1) =
          (Finset.range (k + 1)).filter (fun j ↦ j ≤ p) := fun p _ ↦ by
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hlhs p hp]]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hj_bound : ∀ j ∈ Finset.range (k + 1),
        ∑ p ∈ P.filter (fun p ↦ j ≤ p), aSq k * ‖ξSlice (p + k - 2 * j)‖ ^ 2 ≤
          aSq k * ‖ξ‖ ^ 2 := by
      intro j hj
      have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (haSq_nn k)
      have hinj_p : Set.InjOn (fun p ↦ p + k - 2 * j) (P.filter fun p ↦ j ≤ p) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        omega
      rw [← Finset.sum_image (f := fun m ↦ ‖ξSlice m‖ ^ 2) hinj_p]
      exact sum_norm_sq_ell2SphereProj_le _ ξ
    exact (hstep₁.trans_eq hswap_pj).trans
      ((Finset.sum_le_sum hj_bound).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring))
  calc
    ∑ g ∈ G₀, ‖η g‖ ^ 2
        = ∑ p ∈ P, ∑ g ∈ G₀.filter (fun g ↦ FreeGroup.wordLength g = p), ‖η g‖ ^ 2 :=
          (sum_fiber_image G₀ FreeGroup.wordLength _).symm
    _ ≤ ∑ p ∈ P, ∑ g ∈ G₀.filter (fun g ↦ FreeGroup.wordLength g = p),
          2 * ∑ k ∈ Finset.range (N + 1),
            (1 + (k : ℝ)) ^ 3 * ∑ j ∈ Finset.range (min k p + 1),
              ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun g hg ↦
            hpt_bound p g (Finset.mem_filter.mp hg).2
    _ = 2 * ∑ k ∈ Finset.range (N + 1), (1 + (k : ℝ)) ^ 3 *
          ∑ p ∈ P, ∑ j ∈ Finset.range (min k p + 1),
            ∑ g ∈ G₀.filter (fun g ↦ FreeGroup.wordLength g = p),
              ‖ηPiece k (p + k - 2 * j) p g‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]; congr 1
          conv_lhs =>
            arg 2; ext p; rw [Finset.sum_comm]; arg 2; ext k
            rw [← Finset.mul_sum, Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑ k ∈ Finset.range (N + 1),
          (1 + (k : ℝ)) ^ 3 * ((1 + (k : ℝ)) * aSq k * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_inner k) (by positivity))
            zero_le_two
    _ = 2 * S_norm * ‖ξ‖ ^ 2 := by
          rw [← hS_decomp, mul_assoc, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (Real.sqrt 2 * Real.sqrt S_norm * ‖ξ‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hS_nn]

/-- **Haagerup's Rapid-Decay Inequality** (constant-$2$ form, Haagerup 1978, Lemma 1.4): for any
alphabet $\alpha$ and any $f \in \mathbb{C}[F_\alpha]$,
$\|\lambda(f)\|_{C^*_r(F_\alpha)} \le 2 \,
(\sum_{w \in \mathrm{supp}(f)} |f(w)|^2 (1 + |w|)^4)^{1/2}$. -/
theorem norm_reducedGroupCStar_le_two_mul_sqrt_sum {α : Type*}
    (f : MonoidAlgebra ℂ (FreeGroup α)) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (FreeGroup α) f‖ ≤
      2 * Real.sqrt
        (∑ w ∈ f.coeff.support, ‖f.coeff w‖ ^ 2 * (1 + (FreeGroup.wordLength w : ℝ)) ^ 4) :=
  (norm_reducedGroupCStar_le_sqrt_two_mul_sqrt_sum f).trans
    (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (Real.sqrt_nonneg _))

end HaagerupInequality

/-! ### 4. Kesten's Exact Operator Norm $\sqrt{3} / 2$ on `FreeGroup (Fin 2)` -/

section KestenSimpleWalkFinTwo

/-- The symmetric simple random walk element
$\frac{1}{4}(a + a^{-1} + b + b^{-1}) \in \mathbb{C}[F_2]$ on `FreeGroup (Fin 2)`. -/
noncomputable def simpleWalkFinTwo : MonoidAlgebra ℂ (FreeGroup (Fin 2)) :=
  (1 / 4 : ℂ) •
    (MonoidAlgebra.single (FreeGroup.of 0) 1 +
      MonoidAlgebra.single (FreeGroup.of 0)⁻¹ 1 +
      MonoidAlgebra.single (FreeGroup.of 1) 1 +
      MonoidAlgebra.single (FreeGroup.of 1)⁻¹ 1)

/-- Definitional expansion of `PaperLib.FreeGroup.simpleWalkFinTwo`. -/
theorem simpleWalkFinTwo_def :
    simpleWalkFinTwo =
      (1 / 4 : ℂ) •
        (MonoidAlgebra.single (FreeGroup.of 0) 1 +
          MonoidAlgebra.single (FreeGroup.of 0)⁻¹ 1 +
          MonoidAlgebra.single (FreeGroup.of 1) 1 +
          MonoidAlgebra.single (FreeGroup.of 1)⁻¹ 1) := by
  rw [simpleWalkFinTwo]

private lemma leftRegular_simpleWalkFinTwo_apply (ξ : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2)
    (w : FreeGroup (Fin 2)) :
    PaperLib.groupAlgebraToLeftRegular (FreeGroup (Fin 2)) simpleWalkFinTwo ξ w =
      (1 / 4 : ℂ) * ∑ s : Fin 2 × Bool, ξ (mk [s] * w) := by
  rw [simpleWalkFinTwo_def, map_smul, map_add, map_add, map_add]
  simp only [PaperLib.groupAlgebraToLeftRegular_single, one_smul, smul_apply, add_apply,
    smul_eq_mul, PaperLib.leftRegularCLM_apply, inv_inv]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
  have h0f : mk [((0 : Fin 2), false)] = (FreeGroup.of 0)⁻¹ := by
    simp [FreeGroup.of, inv_mk, invRev]
  have h1f : mk [((1 : Fin 2), false)] = (FreeGroup.of 1)⁻¹ := by
    simp [FreeGroup.of, inv_mk, invRev]
  rw [show mk [((0 : Fin 2), true)] = FreeGroup.of 0 from rfl, h0f,
    show mk [((1 : Fin 2), true)] = FreeGroup.of 1 from rfl, h1f]
  ring

private noncomputable def kestenWeight (w : FreeGroup (Fin 2)) : ℝ :=
  (Real.sqrt 3) ^ (-(FreeGroup.wordLength w : ℤ))

private lemma kestenWeight_pos (w : FreeGroup (Fin 2)) : 0 < kestenWeight w :=
  zpow_pos (by positivity) _

private lemma kestenWeight_one : kestenWeight 1 = 1 := by simp [kestenWeight]

private lemma sum_kestenWeight_neighbors_eq {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    (1 / 4 : ℝ) * ∑ s : Fin 2 × Bool, kestenWeight (mk [s] * w) =
      (Real.sqrt 3 / 2) * kestenWeight w := by
  have hne : w.toWord ≠ [] := by simpa using hw
  cases hword : w.toWord with
  | nil => exact (hne hword).elim
  | cons hd tl =>
    set k := tl.length
    have hw_len : FreeGroup.wordLength w = k + 1 := by rw [wordLength_def, hword, List.length_cons]
    set s₀ : Fin 2 × Bool := (hd.1, !hd.2)
    have hs₀_len : FreeGroup.wordLength (mk [s₀] * w) = k := by
      rw [wordLength_def, toWord_mk_mul_eq s₀.1 s₀.2 w, hword, List.head?_cons]
      have hmatch : some hd = some (s₀.1, !s₀.2) := by rcases hd with ⟨i, b⟩; simp [s₀]
      simp only [hmatch, ↓reduceIte, List.tail_cons]; rfl
    have hother_len : ∀ s ∈ (Finset.univ : Finset (Fin 2 × Bool)).erase s₀,
        FreeGroup.wordLength (mk [s] * w) = k + 2 := by
      intro s hs
      have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
      rw [wordLength_def, toWord_mk_mul_eq s.1 s.2 w, hword, List.head?_cons]
      have hnomatch : some hd ≠ some (s.1, !s.2) := fun hbad ↦ hs_ne <| by
        have hinj := Option.some.inj hbad
        rcases hd with ⟨i, b⟩; rcases s with ⟨j, c⟩
        rcases Prod.mk.inj hinj with ⟨rfl, hb⟩
        cases b <;> cases c <;> simp [s₀] at hb ⊢
      simp only [hnomatch, ↓reduceIte, List.length_cons]; rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have hcard : ((Finset.univ : Finset (Fin 2 × Bool)).erase s₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
    have hs₀_val : kestenWeight (mk [s₀] * w) = kestenWeight w * Real.sqrt 3 := by
      dsimp only [kestenWeight]; rw [hs₀_len, hw_len]
      rw [show -(k : ℤ) = -((k + 1 : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by positivity), zpow_one]
    have hother_val : ∀ s ∈ (Finset.univ : Finset (Fin 2 × Bool)).erase s₀,
        kestenWeight (mk [s] * w) = kestenWeight w * (Real.sqrt 3)⁻¹ := by
      intro s hs; dsimp only [kestenWeight]; rw [hother_len s hs, hw_len]
      rw [show -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ (by positivity), zpow_one, div_eq_mul_inv]
    rw [hs₀_val, Finset.sum_congr rfl hother_val, Finset.sum_const, hcard, nsmul_eq_mul]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne3]; rw [hsq3]; ring

private lemma sum_kestenWeight_neighbors_le (w : FreeGroup (Fin 2)) :
    (1 / 4 : ℝ) * ∑ s : Fin 2 × Bool, kestenWeight (mk [s] * w) ≤
      (Real.sqrt 3 / 2) * kestenWeight w := by
  by_cases hw : w = 1
  · subst hw
    have h1 : ∀ s : Fin 2 × Bool, kestenWeight (mk [s] * 1) = (Real.sqrt 3)⁻¹ := fun s ↦ by
      rw [mul_one]; dsimp only [kestenWeight]
      rw [wordLength_def, toWord_mk, reduce_singleton, List.length_singleton]; simp
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, kestenWeight_one, mul_one]
    have hpos3 : 0 < Real.sqrt 3 := by positivity
    rw [show (1 / 4 : ℝ) * ((2 * 2 : ℕ) * (Real.sqrt 3)⁻¹) = (Real.sqrt 3)⁻¹ by push_cast; ring,
      inv_eq_one_div, div_le_div_iff₀ hpos3 zero_lt_two]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · exact (sum_kestenWeight_neighbors_eq hw).le

/-- **Kesten Upper Bound on $F_2$**: the simple random walk element
`PaperLib.FreeGroup.simpleWalkFinTwo` satisfies
$\|\lambda(m)\|_{C^*_r(F_2)} \le \frac{\sqrt{3}}{2}$. -/
theorem norm_reducedGroupCStar_simpleWalkFinTwo_le :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (FreeGroup (Fin 2)) simpleWalkFinTwo‖ ≤
      Real.sqrt 3 / 2 := by
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
  set M := PaperLib.groupAlgebraToLeftRegular (FreeGroup (Fin 2)) simpleWalkFinTwo
  refine ContinuousLinearMap.opNorm_le_bound M (by positivity) fun ξ ↦ ?_
  refine lp2_norm_le_of_forall_sum_sq_le (by positivity) fun S ↦ ?_
  have hpt : ∀ w ∈ S, ‖M ξ w‖ ^ 2 ≤
      (Real.sqrt 3 / 2) * (1 / 4 : ℝ) *
        ∑ s : Fin 2 × Bool, kestenWeight w *
          (‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) := by
    intro w _
    rw [leftRegular_simpleWalkFinTwo_apply, norm_mul,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, mul_pow]
    have hcs := norm_sum_sq_le_weight_mul Finset.univ
      (fun s : Fin 2 × Bool ↦ ξ (mk [s] * w))
      (fun s ↦ kestenWeight (mk [s] * w)) (fun _ _ ↦ kestenWeight_pos _)
    have hnn : 0 ≤ ∑ s : Fin 2 × Bool, ‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (kestenWeight_pos _).le
    calc (1 / 4 : ℝ) ^ 2 * ‖∑ s : Fin 2 × Bool, ξ (mk [s] * w)‖ ^ 2
        ≤ (1 / 4 : ℝ) ^ 2 * ((∑ s : Fin 2 × Bool, kestenWeight (mk [s] * w)) *
            ∑ s : Fin 2 × Bool, ‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((1 / 4 : ℝ) * ∑ s : Fin 2 × Bool, kestenWeight (mk [s] * w)) *
            ((1 / 4 : ℝ) * ∑ s : Fin 2 × Bool,
              ‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) := by ring
      _ ≤ ((Real.sqrt 3 / 2) * kestenWeight w) *
            ((1 / 4 : ℝ) * ∑ s : Fin 2 × Bool,
              ‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) :=
          mul_le_mul_of_nonneg_right (sum_kestenWeight_neighbors_le w)
            (mul_nonneg (by positivity) hnn)
      _ = (Real.sqrt 3 / 2) * (1 / 4 : ℝ) *
            (kestenWeight w * ∑ s : Fin 2 × Bool,
              ‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) := by ring
      _ = (Real.sqrt 3 / 2) * (1 / 4 : ℝ) *
            ∑ s : Fin 2 × Bool, kestenWeight w *
              (‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) := by
          rw [Finset.mul_sum]
  set U : Finset (FreeGroup (Fin 2)) :=
    Finset.univ.biUnion fun s : Fin 2 × Bool ↦ S.image (fun w ↦ mk [s] * w)
  have hshift : ∀ s : Fin 2 × Bool,
      ∑ w ∈ S, kestenWeight w * (‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) ≤
        ∑ u ∈ U, kestenWeight (mk [(s.1, !s.2)] * u) * (‖ξ u‖ ^ 2 / kestenWeight u) := by
    intro s
    have hinj : Set.InjOn (fun w ↦ mk [s] * w) S := fun _ _ _ _ h ↦ mul_left_cancel h
    have heq_img : ∑ w ∈ S, kestenWeight w * (‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) =
        ∑ u ∈ S.image (fun w ↦ mk [s] * w),
          kestenWeight (mk [(s.1, !s.2)] * u) * (‖ξ u‖ ^ 2 / kestenWeight u) := by
      rw [Finset.sum_image
        (f := fun u ↦ kestenWeight (mk [(s.1, !s.2)] * u) * (‖ξ u‖ ^ 2 / kestenWeight u)) hinj]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [← inv_mk_one s, inv_mul_cancel_left]
    rw [heq_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hu ↦ Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hu⟩)
      (fun _ _ _ ↦ mul_nonneg (kestenWeight_pos _).le
        (div_nonneg (sq_nonneg _) (kestenWeight_pos _).le))
  set flipEquiv : Fin 2 × Bool ≃ Fin 2 × Bool :=
    { toFun := fun s ↦ (s.1, !s.2)
      invFun := fun s ↦ (s.1, !s.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  calc
    ∑ w ∈ S, ‖M ξ w‖ ^ 2
        ≤ (Real.sqrt 3 / 2) * (1 / 4 : ℝ) *
            ∑ s : Fin 2 × Bool, ∑ w ∈ S,
              kestenWeight w * (‖ξ (mk [s] * w)‖ ^ 2 / kestenWeight (mk [s] * w)) := by
          refine (Finset.sum_le_sum hpt).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Real.sqrt 3 / 2) * (1 / 4 : ℝ) *
          ∑ s : Fin 2 × Bool, ∑ u ∈ U,
            kestenWeight (mk [(s.1, !s.2)] * u) * (‖ξ u‖ ^ 2 / kestenWeight u) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hshift s) (by positivity)
    _ = (Real.sqrt 3 / 2) * ∑ u ∈ U, (‖ξ u‖ ^ 2 / kestenWeight u) *
          ((1 / 4 : ℝ) * ∑ s : Fin 2 × Bool, kestenWeight (mk [s] * u)) := by
          rw [Finset.sum_comm, mul_assoc, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hbij := Fintype.sum_equiv flipEquiv
            (fun s ↦ kestenWeight (mk [(s.1, !s.2)] * u))
            (fun s ↦ kestenWeight (mk [s] * u)) (fun _ ↦ rfl)
          rw [← Finset.sum_mul, hbij]; ring
    _ ≤ (Real.sqrt 3 / 2) * ∑ u ∈ U, (‖ξ u‖ ^ 2 / kestenWeight u) *
          ((Real.sqrt 3 / 2) * kestenWeight u) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
              (sum_kestenWeight_neighbors_le u)
              (div_nonneg (sq_nonneg _) (kestenWeight_pos u).le)) (by positivity)
    _ = (Real.sqrt 3 / 2) ^ 2 * ∑ u ∈ U, ‖ξ u‖ ^ 2 := by
          have hcancel : ∀ u ∈ U, (‖ξ u‖ ^ 2 / kestenWeight u) *
              ((Real.sqrt 3 / 2) * kestenWeight u) = (Real.sqrt 3 / 2) * ‖ξ u‖ ^ 2 := fun u _ ↦ by
            have hpos := (kestenWeight_pos u).ne'; field_simp [hpos]
          rw [Finset.sum_congr rfl hcancel, ← Finset.mul_sum]; ring
    _ ≤ (Real.sqrt 3 / 2 * ‖ξ‖) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (lp2_sum_norm_sq_le ξ U) (by positivity)

private lemma sum_kestenWeight_sq_wordSphereFinset_succ (k : ℕ) :
    ∑ w ∈ wordSphereFinset (Fin 2) (k + 1), kestenWeight w ^ 2 = 4 / 3 := by
  have hconst : ∀ w ∈ wordSphereFinset (Fin 2) (k + 1),
      kestenWeight w ^ 2 = ((3 : ℝ) ^ (k + 1))⁻¹ := by
    intro w hw
    have hlen : FreeGroup.wordLength w = k + 1 :=
      (wordLength_def w).trans ((mem_wordSphereFinset_iff (Fin 2)).mp hw)
    dsimp only [kestenWeight]
    rw [hlen, ← zpow_natCast _ 2, ← zpow_mul,
      show -((k + 1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ)) by ring,
      zpow_mul, zpow_natCast, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), zpow_neg, zpow_natCast]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_wordSphereFinset_succ (Fin 2) k,
    Fintype.card_fin, show 2 * 2 - 1 = 3 by omega, show 2 * 2 = 4 by omega, nsmul_eq_mul]
  push_cast; rw [pow_succ]
  have hpow3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hpow3]

/-- **Kesten Lower Bound on $F_2$**: the simple random walk element
`PaperLib.FreeGroup.simpleWalkFinTwo` satisfies
$\frac{\sqrt{3}}{2} \le \|\lambda(m)\|_{C^*_r(F_2)}$. -/
theorem le_norm_reducedGroupCStar_simpleWalkFinTwo :
    Real.sqrt 3 / 2 ≤
      ‖PaperLib.groupAlgebraToReducedGroupCStar (FreeGroup (Fin 2)) simpleWalkFinTwo‖ := by
  rw [MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar]
  set M := PaperLib.groupAlgebraToLeftRegular (FreeGroup (Fin 2)) simpleWalkFinTwo
  have hN_ineq : ∀ N : ℕ, (N : ℝ) ≤ ‖M‖ ^ 2 * (7 / 3 + (4 / 3 : ℝ) * N) := by
    intro N
    let ξN : lp (fun _ : FreeGroup (Fin 2) ↦ ℂ) 2 :=
      ∑ w ∈ wordBallFinset (Fin 2) (N + 1),
        (kestenWeight w : ℂ) • PaperLib.ell2Basis (FreeGroup (Fin 2)) w
    have hξN_apply : ∀ x : FreeGroup (Fin 2),
        ξN x = if x ∈ wordBallFinset (Fin 2) (N + 1) then (kestenWeight x : ℂ) else 0 := by
      intro x; dsimp only [ξN]; rw [lp2_sum_apply]
      have hterm : ∀ w : FreeGroup (Fin 2),
          ((kestenWeight w : ℂ) • PaperLib.ell2Basis (FreeGroup (Fin 2)) w) x =
            if w = x then (kestenWeight x : ℂ) else 0 := fun w ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hwx : x = w
        · subst hwx; simp
        · have hne : w ≠ x := fun h ↦ hwx h.symm
          rw [PaperLib.ell2Basis_apply_of_ne hwx, mul_zero]; simp only [hne, ↓reduceIte]
      simp_rw [hterm]
      split_ifs with hx
      · rw [Finset.sum_eq_single x]
        · simp
        · exact fun w _ hwx ↦ by simp only [hwx, ↓reduceIte]
        · exact fun hnot ↦ (hnot hx).elim
      · refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
        simp only [hwx, ↓reduceIte]
    have hξN_norm_sq : ‖ξN‖ ^ 2 = 7 / 3 + (4 / 3 : ℝ) * N := by
      have hfin_sum : HasSum (fun x : FreeGroup (Fin 2) ↦ ‖ξN x‖ ^ 2)
          (∑ x ∈ wordBallFinset (Fin 2) (N + 1), ‖ξN x‖ ^ 2) :=
        hasSum_sum_of_ne_finset_zero fun x hx ↦ by
          rw [hξN_apply x]; simp only [hx, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
      rw [(lp2_hasSum_norm_sq ξN).unique hfin_sum]
      have hterm_sq : ∀ x ∈ wordBallFinset (Fin 2) (N + 1), ‖ξN x‖ ^ 2 = kestenWeight x ^ 2 := by
        intro x hx; rw [hξN_apply x]
        simp only [hx, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (kestenWeight_pos x).le]
      rw [Finset.sum_congr rfl hterm_sq, wordBallFinset_def,
        Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_wordSphereFinset (Fin 2) hne,
        Finset.sum_range_succ', wordSphereFinset_zero, Finset.sum_singleton, kestenWeight_one,
        one_pow]
      simp_rw [sum_kestenWeight_sq_wordSphereFinset_succ]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    set T : Finset (FreeGroup (Fin 2)) :=
      (Finset.range N).biUnion fun k ↦ wordSphereFinset (Fin 2) (k + 1)
    have hT_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun k ↦ wordSphereFinset (Fin 2) (k + 1)) :=
      fun _ _ _ _ hne ↦ disjoint_wordSphereFinset (Fin 2) (by omega)
    have hMξN_on_T : ∀ w ∈ T, ‖M ξN w‖ ^ 2 = (3 / 4 : ℝ) * kestenWeight w ^ 2 := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨k, hk, hwk⟩
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hw_len : w.toWord.length = k + 1 := (mem_wordSphereFinset_iff (Fin 2)).mp hwk
      have hw_ne : w ≠ 1 := fun h1 ↦ by rw [h1, toWord_one, List.length_nil] at hw_len; omega
      have hnb_mem : ∀ s : Fin 2 × Bool, mk [s] * w ∈ wordBallFinset (Fin 2) (N + 1) := fun s ↦ by
        rw [mem_wordBallFinset_iff]
        have hle := FreeGroup.norm_mul_le (mk [s]) w
        have hs1 : (mk [s]).toWord.length = 1 := by
          rw [toWord_mk, reduce_singleton, List.length_singleton]
        change (mk [s] * w).toWord.length ≤ (mk [s]).toWord.length + w.toWord.length at hle
        omega
      have hM_val : M ξN w = (((Real.sqrt 3 / 2) * kestenWeight w : ℝ) : ℂ) := by
        rw [leftRegular_simpleWalkFinTwo_apply]
        have hnb_val : ∀ s ∈ (Finset.univ : Finset (Fin 2 × Bool)),
            ξN (mk [s] * w) = (kestenWeight (mk [s] * w) : ℂ) := fun s _ ↦ by
          rw [hξN_apply]; simp only [hnb_mem s, ↓reduceIte]
        rw [Finset.sum_congr rfl hnb_val, ← Complex.ofReal_sum,
          show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, sum_kestenWeight_neighbors_eq hw_ne]
      rw [hM_val, Complex.norm_real]
      have hpos : 0 ≤ (Real.sqrt 3 / 2) * kestenWeight w :=
        mul_nonneg (by positivity) (kestenWeight_pos w).le
      rw [Real.norm_of_nonneg hpos, mul_pow, div_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num
    have hsum_T : ∑ w ∈ T, ‖M ξN w‖ ^ 2 = (N : ℝ) := by
      rw [Finset.sum_congr rfl hMξN_on_T, Finset.sum_biUnion hT_disj]
      have hk_sum : ∀ k ∈ Finset.range N,
          ∑ w ∈ wordSphereFinset (Fin 2) (k + 1), (3 / 4 : ℝ) * kestenWeight w ^ 2 = 1 :=
        fun k _ ↦ by rw [← Finset.mul_sum, sum_kestenWeight_sq_wordSphereFinset_succ k]; norm_num
      rw [Finset.sum_congr rfl hk_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc
      (N : ℝ) = ∑ w ∈ T, ‖M ξN w‖ ^ 2 := hsum_T.symm
      _ ≤ ‖M ξN‖ ^ 2 := lp2_sum_norm_sq_le (M ξN) T
      _ ≤ (‖M‖ * ‖ξN‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm ξN) 2
      _ = ‖M‖ ^ 2 * (7 / 3 + (4 / 3 : ℝ) * N) := by rw [mul_pow, hξN_norm_sq]
  by_contra! hlt
  have hsq_lt : ‖M‖ ^ 2 < 3 / 4 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg M) (by positivity)).mpr hlt
    rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] at h1; linarith
  set δ : ℝ := 1 - (4 / 3 : ℝ) * ‖M‖ ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (((7 / 3 : ℝ) * ‖M‖ ^ 2) / δ)
  have hmul_gt := (div_lt_iff₀ hδ_pos).mp hN_gt
  have hle := hN_ineq N
  dsimp only [δ] at hmul_gt
  linarith

/-- **Kesten's Exact Operator Norm on $F_2$**: the simple random walk element
`PaperLib.FreeGroup.simpleWalkFinTwo` $= \frac{1}{4}(a + a^{-1} + b + b^{-1}) \in \mathbb{C}[F_2]$
satisfies $\|\lambda(m)\|_{C^*_r(F_2)} = \frac{\sqrt{3}}{2}$. -/
theorem norm_reducedGroupCStar_simpleWalkFinTwo :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (FreeGroup (Fin 2)) simpleWalkFinTwo‖ =
      Real.sqrt 3 / 2 :=
  le_antisymm norm_reducedGroupCStar_simpleWalkFinTwo_le le_norm_reducedGroupCStar_simpleWalkFinTwo

end KestenSimpleWalkFinTwo

end FreeGroup

end PaperLib
