module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent

/-!
# Scalar Homotheties, Transvections, Center Classification, and the Projective General Linear Group

This module develops the coordinate-free theory of scalar homotheties, elementary transvections,
the center of $\mathrm{GL}_R(M)$, and the projective general linear group $\mathrm{PGL}_R(M)$:

- over any commutative semiring $R$ and $R$-module $M$, the scalar homothety homomorphism
  `LinearMap.GeneralLinearGroup.scalar` ($R^\times \to \mathrm{GL}_R(M)$), its centrality,
  injectivity on faithful modules, transport under linear equivalences, and compatibility with
  matrix scalar homotheties along finite bases;
- over any associative ring $R$ and additive-group left $R$-module $M$, coordinate-free elementary
  transvections `LinearMap.GeneralLinearGroup.transvection`, their unipotence of index two, the
  pointwise commutator criterion `LinearMap.GeneralLinearGroup.commute_transvection_iff`, and an
  explicit pair of unipotent transvections on $\mathbb{Z} \times \mathbb{Z}$ whose product is not
  unipotent;
- over any commutative ring $R$ and free $R$-module $M$ of arbitrary (finite, infinite, or zero)
  rank, the center classification `LinearMap.GeneralLinearGroup.center_eq_range_scalar`
  ($Z(\mathrm{GL}_R(M)) = \mathrm{im}(\sigma_{R, M})$), the canonical group isomorphism
  `LinearMap.GeneralLinearGroup.scalarEquivCenter` ($R^\times \simeq Z(\mathrm{GL}_R(M))$) on
  faithful free modules, non-vacuity witnesses on $\mathbb{Q} \times \mathbb{Q}$, and a sharp
  non-free counterexample `LinearMap.GeneralLinearGroup.shearIntZModTwo` on the faithful finitely
  generated $\mathbb{Z}$-module $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$ showing
  $\mathrm{im}(\sigma_{\mathbb{Z}, M}) \subsetneq Z(\mathrm{GL}_{\mathbb{Z}}(M))$;
- over any semiring $R$ and left $R$-module $M$ (and specialized to commutative rings and free
  modules), the coordinate-free projective general linear group `LinearMap.ProjGenLinGroup`, its
  universal quotient projection
  and lifting over free modules, functorial transport under linear equivalences, finite-basis
  isomorphism with `Matrix.ProjGenLinGroup`, and canonical left action on the submodule lattice
  `Submodule R M` when $M$ is free over $R$.

## Main declarations

- `LinearMap.GeneralLinearGroup.scalar`: the scalar homothety homomorphism
  $R^\times \to \mathrm{GL}_R(M)$ induced by `algebraMap R (Module.End R M)`.
- `LinearMap.GeneralLinearGroup.scalar_commute`,
  `LinearMap.GeneralLinearGroup.range_scalar_le_center`,
  `LinearMap.GeneralLinearGroup.scalar_injective`,
  `LinearMap.GeneralLinearGroup.congrLinearEquiv_scalar`,
  `LinearMap.GeneralLinearGroup.toLin'_scalar`: centrality, faithfulness, functoriality, and
  matrix-basis compatibility of scalar homotheties.
- `LinearMap.GeneralLinearGroup.transvection`,
  `LinearMap.GeneralLinearGroup.sub_one_transvection_sq`,
  `LinearMap.GeneralLinearGroup.isUnipotent_transvection`,
  `LinearMap.GeneralLinearGroup.commute_transvection_iff`: coordinate-free elementary transvections
  in $\mathrm{GL}_R(M)$, their unipotence, and their commutation criterion.
- `LinearMap.GeneralLinearGroup.intTransvectionUpper`,
  `LinearMap.GeneralLinearGroup.intTransvectionLower`,
  `LinearMap.GeneralLinearGroup.not_isUnipotent_intTransvectionUpper_mul_lower`: unipotent
  transvections on $\mathbb{Z} \times \mathbb{Z}$ whose product is not unipotent.
- `LinearMap.GeneralLinearGroup.center_eq_range_scalar`,
  `LinearMap.GeneralLinearGroup.mem_center_iff_of_free`,
  `LinearMap.GeneralLinearGroup.scalarEquivCenter`: center classification and unit-group
  isomorphism for $\mathrm{GL}_R(M)$ over arbitrary-rank free modules.
- `LinearMap.GeneralLinearGroup.shearIntZModTwo`,
  `LinearMap.GeneralLinearGroup.range_scalar_lt_center_int_prod_zmod_two`: non-scalar central shear
  on the faithful finitely generated non-free $\mathbb{Z}$-module
  $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$.
- `LinearMap.ProjGenLinGroup`, `LinearMap.ProjGenLinGroup.mk`,
  `LinearMap.ProjGenLinGroup.liftOfFree`,
  `LinearMap.ProjGenLinGroup.congrLinearEquiv`,
  `LinearMap.ProjGenLinGroup.equivMatrixPGL`,
  `LinearMap.ProjGenLinGroup.instMulActionSubmodule`: coordinate-free projective
  general linear group, universal lifting, functoriality, matrix identification, and submodule
  lattice action.

## References

* Emmanuel Breuillard, *An exposition of Jordan's original proof of his theorem on finite
  subgroups of $\GL_n(\C)$*, arXiv:2305.00722 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

namespace GeneralLinearGroup

/-! ### Scalar Homothety Homomorphism -/

/-- The scalar homothety group homomorphism $\sigma_{R, M} : R^\times \to \mathrm{GL}_R(M)$ over a
commutative semiring $R$, sending each unit $u \in R^\times$ to the invertible $R$-linear homothety
$x \mapsto u \cdot x$. -/
def scalar (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Rˣ →* GeneralLinearGroup R M :=
  Units.map (algebraMap R (Module.End R M)).toMonoidHom

section ScalarSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Explicit unfolding of `scalar` as `Units.map` applied to `algebraMap R (Module.End R M)`. -/
theorem scalar_def (u : Rˣ) :
    scalar R M u = Units.map (algebraMap R (Module.End R M)).toMonoidHom u :=
  rfl

@[simp, grind =]
theorem val_scalar (u : Rˣ) :
    ((scalar R M u : GeneralLinearGroup R M) : Module.End R M) =
      algebraMap R (Module.End R M) u :=
  rfl

@[simp, grind =]
theorem scalar_apply (u : Rˣ) (x : M) :
    (scalar R M u : M → M) x = (u : R) • x :=
  rfl

@[simp, grind =]
theorem scalar_smul (u : Rˣ) (x : M) :
    scalar R M u • x = (u : R) • x :=
  rfl

/-- The linear equivalence underlying `scalar R M u` is `u • LinearEquiv.refl R M`. -/
theorem toLinearEquiv_scalar (u : Rˣ) :
    (scalar R M u).toLinearEquiv = u • LinearEquiv.refl R M := by
  ext x
  rfl

@[simp, grind =]
theorem val_scalar_inv (u : Rˣ) :
    (((scalar R M u)⁻¹ : GeneralLinearGroup R M) : Module.End R M) =
      algebraMap R (Module.End R M) (u⁻¹ : Rˣ) :=
  rfl

/-- Every scalar homothety commutes with every element of `GeneralLinearGroup R M`. -/
theorem scalar_commute (u : Rˣ) (g : GeneralLinearGroup R M) :
    Commute (scalar R M u) g :=
  Units.ext <| Algebra.commute_algebraMap_left (u : R) (g : Module.End R M)

/-- The image of the scalar homothety homomorphism lies in the center of
`GeneralLinearGroup R M`. -/
theorem range_scalar_le_center :
    (scalar R M).range ≤ Subgroup.center (GeneralLinearGroup R M) := by
  rintro _ ⟨u, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun g ↦ (scalar_commute u g).symm

/-- On a faithful $R$-module $M$, the scalar homothety homomorphism
`scalar R M : Rˣ →* GeneralLinearGroup R M` is injective. -/
theorem scalar_injective [FaithfulSMul R M] :
    Function.Injective (scalar R M) := by
  intro u v huv
  ext
  exact eq_of_smul_eq_smul fun x : M ↦ DFunLike.congr_fun (Units.ext_iff.mp huv) x

/-- Transporting a scalar homothety by conjugation along an $R$-linear equivalence
$e : M \simeq_R N$ yields the corresponding scalar homothety on $N$. -/
@[grind =]
theorem congrLinearEquiv_scalar (e : M ≃ₗ[R] N) (u : Rˣ) :
    congrLinearEquiv e (scalar R M u) = scalar R N u := by
  ext x
  simp

/-- Every scalar homothety fixes every $R$-submodule $W \le M$ setwise under `Submodule.map`. -/
theorem submodule_map_scalar (u : Rˣ) (W : Submodule R M) :
    W.map (scalar R M u : M →ₗ[R] M) = W := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact W.smul_mem (u : R) hw
  · intro hx
    refine ⟨((u⁻¹ : Rˣ) : R) • x, W.smul_mem ((u⁻¹ : Rˣ) : R) hx, ?_⟩
    change (u : R) • ((u⁻¹ : Rˣ) : R) • x = x
    rw [smul_smul, Units.mul_inv, one_smul]

end ScalarSemiring

section ScalarBasis

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- Along any finite $R$-basis $b$ of an additive-group $R$-module $M$ over a commutative ring $R$,
`Matrix.GeneralLinearGroup.toLin' b` sends the scalar matrix `Matrix.GeneralLinearGroup.scalar ι u`
to the module homothety `scalar R M u`. -/
@[simp, grind =]
theorem toLin'_scalar (b : Module.Basis ι R M) (u : Rˣ) :
    Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar ι u) =
      scalar R M u := by
  refine (generalLinearEquiv R M).injective ?_
  ext x
  change (Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar ι u)).toLinearEquiv x
    = (u : R) • x
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  simp [Fintype.linearCombination_apply]

end ScalarBasis

/-! ### Coordinate-Free Elementary Transvections and Commutator Criterion -/

section Transvection

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The coordinate-free elementary transvection $T_{f, v} \in \mathrm{GL}_R(M)$ attached to a linear
functional $f \in M^*$ and a vector $v \in M$ satisfying $f(v) = 0$, acting by
$x \mapsto x + f(x) \cdot v$. -/
def transvection {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    GeneralLinearGroup R M :=
  ofLinearEquiv (LinearEquiv.transvection hfv)

/-- Explicit unfolding of `transvection` as `ofLinearEquiv (LinearEquiv.transvection hfv)`. -/
theorem transvection_def {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    transvection hfv = ofLinearEquiv (LinearEquiv.transvection hfv) :=
  rfl

@[simp, grind =]
theorem val_transvection {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    ((transvection hfv : GeneralLinearGroup R M) : Module.End R M) =
      LinearMap.transvection f v :=
  rfl

@[simp, grind =]
theorem transvection_smul {f : Module.Dual R M} {v : M} (hfv : f v = 0) (x : M) :
    transvection hfv • x = x + f x • v :=
  rfl

@[grind =]
theorem transvection_apply {f : Module.Dual R M} {v : M} (hfv : f v = 0) (x : M) :
    (transvection hfv : M → M) x = x + f x • v :=
  rfl

@[simp, grind =]
theorem toLinearEquiv_transvection {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    (transvection hfv).toLinearEquiv = LinearEquiv.transvection hfv := by
  ext x
  rfl

@[simp]
theorem transvection_inv {f : Module.Dual R M} {v : M} (hfv : f v = 0)
    (hfv' : f (-v) = 0 := by simp [hfv]) :
    (transvection hfv)⁻¹ = transvection hfv' := by
  ext x
  simp [transvection_def, ← ofLinearEquiv_inv, LinearEquiv.transvection.inv_eq hfv hfv']

/-- The inverse of `transvection hfv` also equals the elementary transvection associated to `-f` and
`v`. -/
theorem transvection_inv_neg_left {f : Module.Dual R M} {v : M} (hfv : f v = 0)
    (hfv' : (-f) v = 0 := by simp [hfv]) :
    (transvection hfv)⁻¹ = transvection hfv' := by
  ext x
  simp [transvection_def, ← ofLinearEquiv_inv, LinearEquiv.transvection.inv_eq' hfv hfv']

/-- For any elementary transvection $T_{f, v}$ with $f(v) = 0$, the nilpotent part
$T_{f, v} - \mathrm{id}_M$ has square zero in $\mathrm{End}_R(M)$. -/
theorem sub_one_transvection_sq {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    ((transvection hfv : Module.End R M) - 1) ^ 2 = 0 := by
  ext x
  simp [sq, LinearMap.transvection.apply, hfv]

/-- Every elementary transvection $T_{f, v} \in \mathrm{GL}_R(M)$ with $f(v) = 0$ is unipotent. -/
theorem isUnipotent_transvection {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    IsUnipotent (transvection hfv) :=
  (isUnipotent_def (transvection hfv)).mpr ⟨2, sub_one_transvection_sq hfv⟩

/-- **Transvection Commutator Criterion**: an automorphism $g \in \mathrm{GL}_R(M)$ commutes with
the elementary transvection $T_{f, v}$ ($f(v) = 0$) if and only if
$f(x) \cdot g(v) = f(g(x)) \cdot v$ for every $x \in M$. -/
theorem commute_transvection_iff {g : GeneralLinearGroup R M}
    {f : Module.Dual R M} {v : M} (hfv : f v = 0) :
    Commute g (transvection hfv) ↔
      ∀ x : M, f x • (g : Module.End R M) v = f ((g : Module.End R M) x) • v := by
  rw [commute_iff_eq, Units.ext_iff, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  change (g : Module.End R M) (x + f x • v) =
      (g : Module.End R M) x + f ((g : Module.End R M) x) • v ↔ _
  rw [map_add, map_smul, add_left_cancel_iff]

end Transvection

/-! ### Non-Unipotent Product of Elementary Transvections on $\mathbb{Z} \times \mathbb{Z}$ -/

/-- The upper elementary transvection $(x, y) \mapsto (x + y, y)$ in
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
def intTransvectionUpper : GeneralLinearGroup ℤ (ℤ × ℤ) :=
  transvection (f := LinearMap.snd ℤ ℤ ℤ) (v := (1, 0)) rfl

theorem intTransvectionUpper_def :
    intTransvectionUpper = transvection (f := LinearMap.snd ℤ ℤ ℤ) (v := (1, 0)) rfl :=
  rfl

@[simp, grind =]
theorem intTransvectionUpper_apply (p : ℤ × ℤ) :
    (intTransvectionUpper : Module.End ℤ (ℤ × ℤ)) p = (p.1 + p.2, p.2) := by
  change p + p.2 • ((1, 0) : ℤ × ℤ) = _
  ext <;> simp

/-- The lower elementary transvection $(x, y) \mapsto (x, x + y)$ in
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
def intTransvectionLower : GeneralLinearGroup ℤ (ℤ × ℤ) :=
  transvection (f := LinearMap.fst ℤ ℤ ℤ) (v := (0, 1)) rfl

theorem intTransvectionLower_def :
    intTransvectionLower = transvection (f := LinearMap.fst ℤ ℤ ℤ) (v := (0, 1)) rfl :=
  rfl

@[simp, grind =]
theorem intTransvectionLower_apply (p : ℤ × ℤ) :
    (intTransvectionLower : Module.End ℤ (ℤ × ℤ)) p = (p.1, p.1 + p.2) := by
  change p + p.1 • ((0, 1) : ℤ × ℤ) = _
  ext <;> simp [add_comm]

/-- The upper elementary transvection on $\mathbb{Z} \times \mathbb{Z}$ is unipotent. -/
theorem isUnipotent_intTransvectionUpper : IsUnipotent intTransvectionUpper :=
  isUnipotent_transvection rfl

/-- The lower elementary transvection on $\mathbb{Z} \times \mathbb{Z}$ is unipotent. -/
theorem isUnipotent_intTransvectionLower : IsUnipotent intTransvectionLower :=
  isUnipotent_transvection rfl

private lemma intTransvectionUpper_mul_lower_sub_one_apply (p : ℤ × ℤ) :
    (((intTransvectionUpper * intTransvectionLower : GeneralLinearGroup ℤ (ℤ × ℤ)) :
        Module.End ℤ (ℤ × ℤ)) - 1) p = (p.1 + p.2, p.1) := by
  change (intTransvectionUpper : Module.End ℤ (ℤ × ℤ))
      ((intTransvectionLower : Module.End ℤ (ℤ × ℤ)) p) - p = _
  rw [intTransvectionLower_apply, intTransvectionUpper_apply]
  ext <;> simp

private lemma pow_intTransvectionUpper_mul_lower_sub_one_pos (k : ℕ) :
    1 ≤ (((((intTransvectionUpper * intTransvectionLower : GeneralLinearGroup ℤ (ℤ × ℤ)) :
          Module.End ℤ (ℤ × ℤ)) - 1) ^ k) (1, 0)).1 ∧
      0 ≤ (((((intTransvectionUpper * intTransvectionLower : GeneralLinearGroup ℤ (ℤ × ℤ)) :
            Module.End ℤ (ℤ × ℤ)) - 1) ^ k) (1, 0)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨h1, h2⟩
      rw [pow_succ', mul_apply_eq_comp, intTransvectionUpper_mul_lower_sub_one_apply]
      omega

/-- Although `intTransvectionUpper` and `intTransvectionLower` are both unipotent in
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$, their product is not unipotent. -/
theorem not_isUnipotent_intTransvectionUpper_mul_lower :
    ¬ IsUnipotent (intTransvectionUpper * intTransvectionLower) := by
  rw [isUnipotent_def]
  rintro ⟨k, hk⟩
  have hpos := (pow_intTransvectionUpper_mul_lower_sub_one_pos k).1
  rw [hk, LinearMap.zero_apply, Prod.fst_zero] at hpos
  omega

/-! ### Center of $\mathrm{GL}_R(M)$ over Arbitrary-Rank Free Modules -/

section CenterFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma end_eq_smul_id_of_mem_center_basis
    {ι : Type*} (b : Module.Basis ι R M) (i₀ : ι)
    {g : GeneralLinearGroup R M} (hg : g ∈ Subgroup.center (GeneralLinearGroup R M)) :
    (g : Module.End R M) = b.coord i₀ ((g : Module.End R M) (b i₀)) • LinearMap.id := by
  have hg_off : ∀ {j k : ι}, j ≠ k →
      (g : Module.End R M) (b j) = b.coord k ((g : Module.End R M) (b k)) • b j := by
    intro j k hjk
    have hcoord : b.coord k (b j) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hjk]
    have hcomm : Commute g (transvection hcoord) :=
      (Subgroup.mem_center_iff.mp hg (transvection hcoord)).symm
    have hev := (commute_transvection_iff hcoord).mp hcomm (b k)
    have hck : b.coord k (b k) = 1 := by simp [Module.Basis.coord_apply]
    rwa [hck, one_smul] at hev
  refine b.ext fun i ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  by_cases hi : i = i₀
  · subst hi
    by_cases hex : ∃ j : ι, j ≠ i
    · obtain ⟨j, hj⟩ := hex
      have h1 : (g : Module.End R M) (b j) = b.coord i ((g : Module.End R M) (b i)) • b j :=
        hg_off hj
      have hcj : b.coord j (b j) = 1 := by simp [Module.Basis.coord_apply]
      have hgj : b.coord j ((g : Module.End R M) (b j)) =
          b.coord i ((g : Module.End R M) (b i)) := by
        rw [h1, map_smul, hcj, smul_eq_mul, mul_one]
      rw [← hgj]
      exact hg_off hj.symm
    · push Not at hex
      let _ : Unique ι := ⟨⟨i⟩, hex⟩
      have hdef : (default : ι) = i := rfl
      conv_lhs => rw [← b.linearCombination_repr ((g : Module.End R M) (b i))]
      rw [Finsupp.linearCombination_unique, hdef, Module.Basis.coord_apply]
  · exact hg_off hi

/-- Over any commutative ring $R$ and free $R$-module $M$ (of arbitrary finite, infinite, or zero
rank), the center of $\mathrm{GL}_R(M)$ equals the range of `scalar R M`. -/
theorem center_eq_range_scalar [Module.Free R M] :
    Subgroup.center (GeneralLinearGroup R M) = (scalar R M).range := by
  refine le_antisymm (fun g hg ↦ ?_) range_scalar_le_center
  let b := Module.Free.chooseBasis R M
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R M) with
  | inl _ =>
      have : Subsingleton M := b.repr.toEquiv.subsingleton
      have : Subsingleton (GeneralLinearGroup R M) := (generalLinearEquiv R M).toEquiv.subsingleton
      exact ⟨1, Subsingleton.elim _ _⟩
  | inr hNonempty =>
      obtain ⟨i₀⟩ := hNonempty
      have hg_eq := end_eq_smul_id_of_mem_center_basis b i₀ hg
      have hginv_eq := end_eq_smul_id_of_mem_center_basis b i₀ (Subgroup.inv_mem _ hg)
      set c : R := b.coord i₀ ((g : Module.End R M) (b i₀))
      set d : R := b.coord i₀ (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) (b i₀))
      have hcd : c * d = 1 := by
        have hmul :
            (g : Module.End R M) (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) (b i₀)) =
              b i₀ := by
          change ((g * g⁻¹ : GeneralLinearGroup R M) : Module.End R M) (b i₀) = b i₀
          simp
        have h1 : b.coord i₀ ((g : Module.End R M)
            (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) (b i₀))) = c * d := by
          rw [hg_eq, hginv_eq]
          simp [c, d, Module.Basis.coord_apply, mul_comm]
        rw [hmul] at h1
        have hci : b.coord i₀ (b i₀) = 1 := by simp [Module.Basis.coord_apply]
        exact h1.symm.trans hci
      refine ⟨⟨c, d, hcd, mul_comm c d ▸ hcd⟩, ?_⟩
      ext x
      exact DFunLike.congr_fun hg_eq.symm x

/-- Over a free $R$-module $M$, an automorphism $g \in \mathrm{GL}_R(M)$ belongs to the center if
and only if $g$ is a scalar homothety `scalar R M u` for some $u \in R^\times$. -/
theorem mem_center_iff_of_free [Module.Free R M] {g : GeneralLinearGroup R M} :
    g ∈ Subgroup.center (GeneralLinearGroup R M) ↔ ∃ u : Rˣ, scalar R M u = g := by
  rw [center_eq_range_scalar, MonoidHom.mem_range]

variable (R M) in
/-- For a faithful free $R$-module $M$ over a commutative ring $R$, the scalar homothety
homomorphism induces a canonical group isomorphism $R^\times \simeq Z(\mathrm{GL}_R(M))$. -/
noncomputable def scalarEquivCenter [Module.Free R M] [FaithfulSMul R M] :
    Rˣ ≃* Subgroup.center (GeneralLinearGroup R M) :=
  (MonoidHom.ofInjective (scalar_injective (R := R) (M := M))).trans
    (MulEquiv.subgroupCongr center_eq_range_scalar.symm)

@[simp]
theorem coe_scalarEquivCenter_apply [Module.Free R M] [FaithfulSMul R M] (u : Rˣ) :
    (scalarEquivCenter R M u : GeneralLinearGroup R M) = scalar R M u :=
  rfl

@[simp]
theorem scalarEquivCenter_symm_scalar [Module.Free R M] [FaithfulSMul R M] (u : Rˣ) :
    (scalarEquivCenter R M).symm ⟨scalar R M u, range_scalar_le_center ⟨u, rfl⟩⟩ = u := by
  apply (scalarEquivCenter R M).injective
  apply Subtype.ext
  simp

end CenterFree

/-! ### Non-Free Sharpness on $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$ and Center Witnesses -/

/-- The finitely generated non-free $\mathbb{Z}$-module $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$
is faithful over $\mathbb{Z}$. -/
theorem faithfulSMul_int_prod_zmod_two : FaithfulSMul ℤ (ℤ × ZMod 2) where
  eq_of_smul_eq_smul h := by
    simpa using congrArg Prod.fst (h (1, 0))

/-- The involutive $\mathbb{Z}$-linear shear $(n, \bar{m}) \mapsto (n, \bar{n} + \bar{m})$ in
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z}))$. -/
def shearIntZModTwo : GeneralLinearGroup ℤ (ℤ × ZMod 2) :=
  ofLinearEquiv
    { toFun := fun p ↦ (p.1, (p.1 : ZMod 2) + p.2)
      map_add' := fun p q ↦ by
        ext
        · rfl
        · simp [add_left_comm, add_assoc]
      map_smul' := fun r p ↦ by
        ext
        · simp
        · simp [zsmul_eq_mul]
      invFun := fun p ↦ (p.1, (p.1 : ZMod 2) + p.2)
      left_inv := fun p ↦ by
        ext
        · rfl
        · simp [← add_assoc, CharTwo.add_self_eq_zero]
      right_inv := fun p ↦ by
        ext
        · rfl
        · simp [← add_assoc, CharTwo.add_self_eq_zero] }

@[simp, grind =]
theorem shearIntZModTwo_apply (p : ℤ × ZMod 2) :
    (shearIntZModTwo : Module.End ℤ (ℤ × ZMod 2)) p = (p.1, (p.1 : ZMod 2) + p.2) :=
  rfl

private lemma apply_zero_one_of_gl_int_prod_zmod_two
    (h : GeneralLinearGroup ℤ (ℤ × ZMod 2)) :
    (h : Module.End ℤ (ℤ × ZMod 2)) (0, 1) = (0, 1) := by
  have htwo : (2 : ℤ) • (h : Module.End ℤ (ℤ × ZMod 2)) (0, 1) = 0 := by
    rw [← map_smul]
    have hz : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by
      ext
      · rfl
      · decide
    rw [hz, map_zero]
  have hfst : ((h : Module.End ℤ (ℤ × ZMod 2)) (0, 1)).1 = 0 := by
    have h1 : (2 : ℤ) * ((h : Module.End ℤ (ℤ × ZMod 2)) (0, 1)).1 = 0 :=
      congrArg Prod.fst htwo
    omega
  have hne : (h : Module.End ℤ (ℤ × ZMod 2)) (0, 1) ≠ 0 := by
    intro h0
    have hinj := h.toLinearEquiv.injective
    have : ((0, 1) : ℤ × ZMod 2) = 0 := hinj (by simpa using h0)
    exact one_ne_zero (congrArg Prod.snd this)
  rcases hval : (h : Module.End ℤ (ℤ × ZMod 2)) (0, 1) with ⟨a, x⟩
  rw [hval] at hfst hne
  subst hfst
  fin_cases x
  · exact absurd rfl hne
  · rfl

/-- The shear `shearIntZModTwo` lies in the center of
$\mathrm{GL}_{\mathbb{Z}}(\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z}))$. -/
theorem shearIntZModTwo_mem_center :
    shearIntZModTwo ∈ Subgroup.center (GeneralLinearGroup ℤ (ℤ × ZMod 2)) := by
  rw [Subgroup.mem_center_iff]
  intro h
  refine Units.ext <| LinearMap.ext fun ⟨n, m⟩ ↦ ?_
  have h01 := apply_zero_one_of_gl_int_prod_zmod_two h
  have hinv01 := apply_zero_one_of_gl_int_prod_zmod_two h⁻¹
  have h0m : ∀ x : ZMod 2, (h : Module.End ℤ (ℤ × ZMod 2)) (0, x) = (0, x) := by
    intro x
    fin_cases x
    · exact map_zero _
    · exact h01
  have hinv0m : ∀ x : ZMod 2, ((h⁻¹ : GeneralLinearGroup ℤ (ℤ × ZMod 2)) :
      Module.End ℤ (ℤ × ZMod 2)) (0, x) = (0, x) := by
    intro x
    fin_cases x
    · exact map_zero _
    · exact hinv01
  let a : ℤ := ((h : Module.End ℤ (ℤ × ZMod 2)) (1, 0)).1
  let y : ZMod 2 := ((h : Module.End ℤ (ℤ × ZMod 2)) (1, 0)).2
  let b : ℤ := (((h⁻¹ : GeneralLinearGroup ℤ (ℤ × ZMod 2)) : Module.End ℤ (ℤ × ZMod 2)) (1, 0)).1
  have h10 : (h : Module.End ℤ (ℤ × ZMod 2)) (1, 0) = (a, y) := Prod.ext rfl rfl
  have hab : a * b = 1 := by
    have hcomp : ((h⁻¹ * h : GeneralLinearGroup ℤ (ℤ × ZMod 2)) :
        Module.End ℤ (ℤ × ZMod 2)) (1, 0) = (1, 0) := by simp
    change ((h⁻¹ : GeneralLinearGroup ℤ (ℤ × ZMod 2)) : Module.End ℤ (ℤ × ZMod 2))
        ((h : Module.End ℤ (ℤ × ZMod 2)) (1, 0)) = (1, 0) at hcomp
    have hsplit : (a, y) = a • ((1, 0) : ℤ × ZMod 2) + (0, y) := by ext <;> simp
    rw [h10, hsplit, map_add, map_smul, hinv0m] at hcomp
    simpa [b] using congrArg Prod.fst hcomp
  have ha_mod : (a : ZMod 2) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with ha | ha <;> rw [ha] <;> decide
  have hnm : ∀ (k : ℤ) (x : ZMod 2),
      (h : Module.End ℤ (ℤ × ZMod 2)) (k, x) = (k * a, k • y + x) := by
    intro k x
    have hsplit : (k, x) = k • ((1, 0) : ℤ × ZMod 2) + (0, x) := by ext <;> simp
    rw [hsplit, map_add, map_smul, h10, h0m]
    ext <;> simp
  change (h : Module.End ℤ (ℤ × ZMod 2)) ((shearIntZModTwo : Module.End ℤ (ℤ × ZMod 2)) (n, m)) =
    (shearIntZModTwo : Module.End ℤ (ℤ × ZMod 2)) ((h : Module.End ℤ (ℤ × ZMod 2)) (n, m))
  rw [shearIntZModTwo_apply, hnm, hnm, shearIntZModTwo_apply]
  ext
  · rfl
  · simp [ha_mod, add_left_comm]

/-- The central shear `shearIntZModTwo` is not in the range of `scalar ℤ (ℤ × ZMod 2)`. -/
theorem shearIntZModTwo_notMem_range_scalar :
    shearIntZModTwo ∉ (scalar ℤ (ℤ × ZMod 2)).range := by
  rintro ⟨u, hu⟩
  have hval := congrArg Prod.snd (DFunLike.congr_fun (Units.ext_iff.mp hu) (1, 0))
  change (u : ℤ) • (0 : ZMod 2) = (1 : ZMod 2) + 0 at hval
  simp at hval

/-- **Non-Free Sharpness**: on the faithful finitely generated $\mathbb{Z}$-module
$\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$, the scalar homothety subgroup is strictly contained
in the center of the general linear group. -/
theorem range_scalar_lt_center_int_prod_zmod_two :
    (scalar ℤ (ℤ × ZMod 2)).range < Subgroup.center (GeneralLinearGroup ℤ (ℤ × ZMod 2)) :=
  lt_of_le_of_ne range_scalar_le_center
    fun h ↦ shearIntZModTwo_notMem_range_scalar (h ▸ shearIntZModTwo_mem_center)

/-- Non-vacuity witness: $\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$ admits a
non-identity central automorphism ($-\mathrm{id}$). -/
theorem exists_mem_center_ne_one :
    ∃ g : GeneralLinearGroup ℚ (ℚ × ℚ),
      g ∈ Subgroup.center (GeneralLinearGroup ℚ (ℚ × ℚ)) ∧ g ≠ 1 := by
  refine ⟨scalar ℚ (ℚ × ℚ) (-1), range_scalar_le_center ⟨-1, rfl⟩, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst (DFunLike.congr_fun (Units.ext_iff.mp h) (1, 0))
  change (-1 : ℚ) * 1 = 1 at h1
  exact absurd (by simpa using h1 : (-1 : ℚ) = 1) (by decide)

/-- Non-degeneracy witness: $\mathrm{GL}_{\mathbb{Q}}(\mathbb{Q} \times \mathbb{Q})$ admits an
automorphism outside its center (coordinate swap). -/
theorem exists_notMem_center :
    ∃ g : GeneralLinearGroup ℚ (ℚ × ℚ),
      g ∉ Subgroup.center (GeneralLinearGroup ℚ (ℚ × ℚ)) := by
  let swap : GeneralLinearGroup ℚ (ℚ × ℚ) := ofLinearEquiv (LinearEquiv.prodComm ℚ ℚ ℚ)
  have hsnd : LinearMap.snd ℚ ℚ ℚ (1, 0) = 0 := rfl
  let shear : GeneralLinearGroup ℚ (ℚ × ℚ) :=
    transvection (f := LinearMap.snd ℚ ℚ ℚ) (v := (1, 0)) hsnd
  refine ⟨swap, fun h ↦ ?_⟩
  have hcomm := Subgroup.mem_center_iff.mp h shear
  have hval := congrArg Prod.fst (DFunLike.congr_fun (Units.ext_iff.mp hcomm) (1, 0))
  have hlhs :
      (((shear * swap : GeneralLinearGroup ℚ (ℚ × ℚ)) : Module.End ℚ (ℚ × ℚ)) (1, 0)).1 = 1 := by
    change ((0 : ℚ) + 1 * 1) = 1
    simp
  have hrhs :
      (((swap * shear : GeneralLinearGroup ℚ (ℚ × ℚ)) : Module.End ℚ (ℚ × ℚ)) (1, 0)).1 = 0 := by
    change ((0 : ℚ) + 0 * 0) = 0
    simp
  exact one_ne_zero (hlhs.symm.trans (hval.trans hrhs))

end GeneralLinearGroup

/-! ### Coordinate-Free Projective General Linear Group -/

/-- The coordinate-free projective general linear group
$\mathrm{PGL}_R(M) \coloneqq \mathrm{GL}_R(M) / Z(\mathrm{GL}_R(M))$ of a left $R$-module $M$
over a semiring $R$. -/
def ProjGenLinGroup (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Type _ :=
  GeneralLinearGroup R M ⧸ Subgroup.center (GeneralLinearGroup R M)
  deriving Group, Inhabited

namespace ProjGenLinGroup

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

variable (R M) in
/-- The canonical surjective quotient homomorphism
$\pi_{R, M} : \mathrm{GL}_R(M) \to \mathrm{PGL}_R(M)$. -/
def mk : GeneralLinearGroup R M →* ProjGenLinGroup R M :=
  QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup R M))

/-- Explicit unfolding of `mk R M` as `QuotientGroup.mk'`. -/
theorem mk_def :
    mk R M = QuotientGroup.mk' (Subgroup.center (GeneralLinearGroup R M)) :=
  rfl

/-- The quotient projection `mk R M : GeneralLinearGroup R M →* ProjGenLinGroup R M`
is surjective. -/
theorem mk_surjective : Function.Surjective (mk R M) :=
  QuotientGroup.mk_surjective

/-- Quotient induction principle for `ProjGenLinGroup R M`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem induction_on {motive : ProjGenLinGroup R M → Prop}
    (x : ProjGenLinGroup R M)
    (hmk : ∀ g : GeneralLinearGroup R M, motive (mk R M g)) : motive x :=
  Quotient.inductionOn x hmk

@[simp, grind =]
theorem ker_mk : (mk R M).ker = Subgroup.center (GeneralLinearGroup R M) :=
  QuotientGroup.ker_mk' _

@[simp, grind =]
theorem mk_eq_one_iff {g : GeneralLinearGroup R M} :
    mk R M g = 1 ↔ g ∈ Subgroup.center (GeneralLinearGroup R M) := by
  rw [← MonoidHom.mem_ker, ker_mk]

/-- Two automorphisms $g, h \in \mathrm{GL}_R(M)$ have equal image in $\mathrm{PGL}_R(M)$ if and
only if $g = z \cdot h$ for some central element $z \in Z(\mathrm{GL}_R(M))$. -/
theorem mk_eq_mk_iff {g h : GeneralLinearGroup R M} :
    mk R M g = mk R M h ↔
      ∃ z ∈ Subgroup.center (GeneralLinearGroup R M), g = z * h := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff]
  constructor
  · intro hgh
    exact ⟨g * h⁻¹, hgh, by group⟩
  · rintro ⟨z, hz, rfl⟩
    simpa using hz

/-- Functorial isomorphism $\mathrm{PGL}(e) : \mathrm{PGL}_R(M) \simeq \mathrm{PGL}_R(N)$ induced
by an $R$-linear equivalence $e : M \simeq_R N$. -/
def congrLinearEquiv (e : M ≃ₗ[R] N) :
    ProjGenLinGroup R M ≃* ProjGenLinGroup R N :=
  QuotientGroup.congr (Subgroup.center (GeneralLinearGroup R M))
    (Subgroup.center (GeneralLinearGroup R N))
    (GeneralLinearGroup.congrLinearEquiv e)
    (Subgroup.map_center_eq (GeneralLinearGroup.congrLinearEquiv e))

@[simp]
theorem congrLinearEquiv_mk (e : M ≃ₗ[R] N) (g : GeneralLinearGroup R M) :
    congrLinearEquiv e (mk R M g) = mk R N (GeneralLinearGroup.congrLinearEquiv e g) :=
  rfl

@[simp]
theorem congrLinearEquiv_refl :
    congrLinearEquiv (LinearEquiv.refl R M) = MulEquiv.refl (ProjGenLinGroup R M) := by
  ext x
  induction x with | hmk g => simp

@[simp]
theorem congrLinearEquiv_symm (e : M ≃ₗ[R] N) :
    (congrLinearEquiv e).symm = congrLinearEquiv e.symm := by
  ext x
  induction x with | hmk g => rfl

@[simp]
theorem congrLinearEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (congrLinearEquiv e₁).trans (congrLinearEquiv e₂) = congrLinearEquiv (e₁.trans e₂) := by
  ext x
  induction x with
  | hmk g =>
    simp only [MulEquiv.trans_apply, congrLinearEquiv_mk]
    rw [← MulEquiv.trans_apply (GeneralLinearGroup.congrLinearEquiv e₁)
      (GeneralLinearGroup.congrLinearEquiv e₂) g,
      GeneralLinearGroup.congrLinearEquiv_trans]

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

@[simp, grind =]
theorem mk_scalar (u : Rˣ) :
    mk R M (GeneralLinearGroup.scalar R M u) = 1 :=
  mk_eq_one_iff.mpr (GeneralLinearGroup.range_scalar_le_center ⟨u, rfl⟩)

end CommSemiring

section MatrixPGL

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- Canonical group isomorphism between the coordinate-free projective general linear group
`ProjGenLinGroup R M` and the matrix projective general linear group
`Matrix.ProjGenLinGroup ι R` determined by a finite $R$-basis $b$ of $M$. -/
noncomputable def equivMatrixPGL (b : Module.Basis ι R M) :
    ProjGenLinGroup R M ≃* Matrix.ProjGenLinGroup ι R :=
  (QuotientGroup.congr (Subgroup.center (Matrix.GeneralLinearGroup ι R))
    (Subgroup.center (GeneralLinearGroup R M))
    (Matrix.GeneralLinearGroup.toLin' b)
    (Subgroup.map_center_eq (Matrix.GeneralLinearGroup.toLin' b))).symm

@[simp]
theorem equivMatrixPGL_mk (b : Module.Basis ι R M) (g : GeneralLinearGroup R M) :
    equivMatrixPGL b (mk R M g) =
      Matrix.ProjGenLinGroup.mk ((Matrix.GeneralLinearGroup.toLin' b).symm g) :=
  rfl

@[simp]
theorem equivMatrixPGL_symm_mk (b : Module.Basis ι R M) (g : Matrix.GeneralLinearGroup ι R) :
    (equivMatrixPGL b).symm (Matrix.ProjGenLinGroup.mk g) =
      mk R M (Matrix.GeneralLinearGroup.toLin' b g) :=
  rfl

end MatrixPGL

section SubmoduleAction

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The monoid homomorphism $\mathrm{GL}_R(M) \to \mathrm{End}(\mathrm{Sub}_R(M))$ sending an
automorphism $g$ to the submodule pushforward $W \mapsto g(W)$. -/
def submoduleEndHom : GeneralLinearGroup R M →* Function.End (Submodule R M) where
  toFun g W := W.map (g : M →ₗ[R] M)
  map_one' := funext fun W ↦ W.map_id
  map_mul' g h := funext fun W ↦ by
    change W.map ((g : M →ₗ[R] M).comp (h : M →ₗ[R] M)) =
      (W.map (h : M →ₗ[R] M)).map (g : M →ₗ[R] M)
    exact W.map_comp (h : M →ₗ[R] M) (g : M →ₗ[R] M)

@[simp]
theorem submoduleEndHom_apply (g : GeneralLinearGroup R M) (W : Submodule R M) :
    submoduleEndHom R M g W = W.map (g : M →ₗ[R] M) :=
  rfl

end SubmoduleAction

section Free

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]

/-- Over a free $R$-module $M$, two automorphisms $g, h \in \mathrm{GL}_R(M)$ project to the same
element of $\mathrm{PGL}_R(M)$ if and only if $g = \sigma_{R, M}(u) \cdot h$ for some unit
$u \in R^\times$. -/
theorem mk_eq_mk_iff_exists_scalar {g h : GeneralLinearGroup R M} :
    mk R M g = mk R M h ↔
      ∃ u : Rˣ, g = GeneralLinearGroup.scalar R M u * h := by
  rw [mk_eq_mk_iff]
  simp only [GeneralLinearGroup.mem_center_iff_of_free]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨GeneralLinearGroup.scalar R M u, ⟨u, rfl⟩, rfl⟩

/-- **Universal Lifting Property of $\mathrm{PGL}_R(M)$**: over a free $R$-module $M$, any monoid
homomorphism $f : \mathrm{GL}_R(M) \to G$ into a monoid $G$ that vanishes on scalar homotheties
descends through `mk R M` to a homomorphism `ProjGenLinGroup R M →* G`. -/
def liftOfFree {G : Type*} [Monoid G] (f : GeneralLinearGroup R M →* G)
    (hf : f.comp (GeneralLinearGroup.scalar R M) = 1) :
    ProjGenLinGroup R M →* G :=
  QuotientGroup.lift (Subgroup.center (GeneralLinearGroup R M)) f <| by
    rwa [GeneralLinearGroup.center_eq_range_scalar, MonoidHom.range_le_ker_iff]

@[simp]
theorem liftOfFree_mk {G : Type*} [Monoid G] (f : GeneralLinearGroup R M →* G)
    (hf : f.comp (GeneralLinearGroup.scalar R M) = 1) (g : GeneralLinearGroup R M) :
    liftOfFree f hf (mk R M g) = f g :=
  rfl

@[simp]
theorem liftOfFree_comp_mk {G : Type*} [Monoid G] (f : GeneralLinearGroup R M →* G)
    (hf : f.comp (GeneralLinearGroup.scalar R M) = 1) :
    (liftOfFree f hf).comp (mk R M) = f :=
  rfl

/-- Uniqueness in the universal lifting property of `ProjGenLinGroup R M`. -/
theorem liftOfFree_unique {G : Type*} [Monoid G] {f : GeneralLinearGroup R M →* G}
    (hf : f.comp (GeneralLinearGroup.scalar R M) = 1)
    {φ : ProjGenLinGroup R M →* G} (hφ : φ.comp (mk R M) = f) :
    φ = liftOfFree f hf := by
  ext x
  induction x with
  | hmk g => exact DFunLike.congr_fun hφ g

/-- Over a free $R$-module $M$, the image action of $\mathrm{GL}_R(M)$ on `Submodule R M` acts
trivially on $Z(\mathrm{GL}_R(M))$ and therefore descends to a canonical left action of
`ProjGenLinGroup R M` on the submodule lattice `Submodule R M`. -/
instance instMulActionSubmodule :
    MulAction (ProjGenLinGroup R M) (Submodule R M) :=
  MulAction.ofEndHom <|
    liftOfFree (submoduleEndHom R M) <|
      MonoidHom.ext fun u ↦ funext fun W ↦ GeneralLinearGroup.submodule_map_scalar u W

@[simp]
theorem mk_smul_submodule (g : GeneralLinearGroup R M) (W : Submodule R M) :
    mk R M g • W = W.map (g : M →ₗ[R] M) :=
  rfl

end Free

end ProjGenLinGroup

end LinearMap
