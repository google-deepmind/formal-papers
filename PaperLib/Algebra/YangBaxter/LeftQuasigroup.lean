module

public import PaperLib.Algebra.LeftBrace.CycleSet
public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.YangBaxter.SetTheoretic

/-!
# Left Non-Degenerate Involutive Solutions, Left Quasigroups, and $\Delta$-Bijective Magmas

Algebraic and categorical correspondence between left non-degenerate involutive quadratic sets,
set-theoretic braid solutions, left quasigroups, $\Delta$-bijective magmas, and Rump cycle sets.

## Main declarations

- `YangBaxter.IsLeftNondegenerate`, `YangBaxter.IsRightNondegenerate`,
  `YangBaxter.IsLeftNondegenerate.involutive_iff_ybeRight`,
  `YangBaxter.IsLeftNondegenerate.isYBESolution_iff_of_involutive`,
  `YangBaxter.IsLeftNondegenerate.isSolHom_tfae`: non-degeneracy, involutivity, braid criterion,
  and four-way morphism equivalence.
- `LeftQuasigroup`, `IsLeftQuasigroup`, `MulHom.map_ldiv`, `LeftQuasigroup.instLeftQuasigroupRange`,
  `exists_mulHom_surjective_not_isLeftQuasigroup`: left quasigroups and Shcherbacov's image theorem.
- `magmaDiag`, `IsDeltaBijective`, `deltaDualOp`, `IsDeltaBijective.bijective_sq`,
  `LeftQuasigroup.isRightNondegenerate_toQuad_iff_isDeltaBijective`,
  `YangBaxter.CycleSet.isDeltaBijective_iff_isNondegenerate`: $\Delta$-bijective magmas and bridges.
- `YangBaxter.LNDIQuadCat`, `LeftQuasigroupCat`, `YangBaxter.LNDIBraidCat`,
  `YangBaxter.CycleSetCat`, `YangBaxter.NDIBraidCat`, `YangBaxter.NDCycleSetCat`,
  `YangBaxter.lndiQuadEquivLeftQuasigroup`, `YangBaxter.lndiBraidEquivCycleSet`,
  `YangBaxter.ndiBraidEquivNDCycleSet`: bundled categories and strictly inverse functors.

## References

* Kaiqiang Zhang, Xiankun Du, *Set-theoretical solutions to the Hom-Yang-Baxter equation and
  Hom-cycle sets*, arXiv:2212.00274 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### Section 1: Left/Right Non-Degenerate and Involutive Quadratic Sets -/

namespace YangBaxter
section QuadraticSet
variable {X X' : Type*}

/-- Left non-degeneracy: every left component map $\lambda_x$ is bijective. -/
def IsLeftNondegenerate (r : X × X → X × X) : Prop := ∀ x : X, Function.Bijective (ybeLeft r x)

lemma isLeftNondegenerate_def (r : X × X → X × X) :
    IsLeftNondegenerate r = ∀ x : X, Function.Bijective (ybeLeft r x) := rfl

@[simp, grind =] lemma isLeftNondegenerate_iff (r : X × X → X × X) :
    IsLeftNondegenerate r ↔ ∀ x : X, Function.Bijective (ybeLeft r x) := Iff.rfl

/-- Right non-degeneracy: every right component map $\rho_y$ is bijective. -/
def IsRightNondegenerate (r : X × X → X × X) : Prop := ∀ y : X, Function.Bijective (ybeRight r y)

lemma isRightNondegenerate_def (r : X × X → X × X) :
    IsRightNondegenerate r = ∀ y : X, Function.Bijective (ybeRight r y) := rfl

@[simp, grind =] lemma isRightNondegenerate_iff (r : X × X → X × X) :
    IsRightNondegenerate r ↔ ∀ y : X, Function.Bijective (ybeRight r y) := Iff.rfl

/-- A quadratic set is left-right non-degenerate iff it is both left and right non-degenerate. -/
theorem isLeftRightNondegenerate_iff_left_and_right (r : X × X → X × X) :
    IsLeftRightNondegenerate r ↔ IsLeftNondegenerate r ∧ IsRightNondegenerate r := Iff.rfl

section Perms
variable {r : X × X → X × X}
/-- Left component permutation $\lambda_x \in \mathrm{Sym}(X)$ of a left non-degenerate map $r$. -/
noncomputable def IsLeftNondegenerate.leftPerm (h : IsLeftNondegenerate r) (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeLeft r x) (h x)

lemma IsLeftNondegenerate.leftPerm_def (h : IsLeftNondegenerate r) (x : X) :
    h.leftPerm x = Equiv.ofBijective (ybeLeft r x) (h x) := rfl

@[simp, grind =] lemma IsLeftNondegenerate.leftPerm_apply (h : IsLeftNondegenerate r) (x y : X) :
    h.leftPerm x y = (r (x, y)).1 := rfl

/-- Left inverse cancellation $\lambda_x^{-1}(\lambda_x(y)) = y$ for `leftPerm`. -/
theorem IsLeftNondegenerate.leftPerm_symm_apply_ybeLeft (h : IsLeftNondegenerate r) (x y : X) :
    (h.leftPerm x).symm (ybeLeft r x y) = y := (h.leftPerm x).symm_apply_apply y

/-- Right inverse cancellation $\lambda_x(\lambda_x^{-1}(y)) = y$ for `leftPerm`. -/
theorem IsLeftNondegenerate.ybeLeft_leftPerm_symm_apply (h : IsLeftNondegenerate r) (x y : X) :
    ybeLeft r x ((h.leftPerm x).symm y) = y := (h.leftPerm x).apply_symm_apply y

/-- Right component permutation $\rho_y \in \mathrm{Sym}(X)$ of a right non-degenerate map $r$. -/
noncomputable def IsRightNondegenerate.rightPerm (h : IsRightNondegenerate r) (y : X) :
    Equiv.Perm X := Equiv.ofBijective (ybeRight r y) (h y)

lemma IsRightNondegenerate.rightPerm_def (h : IsRightNondegenerate r) (y : X) :
    h.rightPerm y = Equiv.ofBijective (ybeRight r y) (h y) := rfl

@[simp, grind =] lemma IsRightNondegenerate.rightPerm_apply (h : IsRightNondegenerate r) (y x : X) :
    h.rightPerm y x = (r (x, y)).2 := rfl

/-- Left inverse cancellation $\rho_y^{-1}(\rho_y(x)) = x$ for `rightPerm`. -/
theorem IsRightNondegenerate.rightPerm_symm_apply_ybeRight (h : IsRightNondegenerate r) (y x : X) :
    (h.rightPerm y).symm (ybeRight r y x) = x := (h.rightPerm y).symm_apply_apply x

/-- Right inverse cancellation $\rho_y(\rho_y^{-1}(x)) = x$ for `rightPerm`. -/
theorem IsRightNondegenerate.ybeRight_rightPerm_symm_apply (h : IsRightNondegenerate r) (y x : X) :
    ybeRight r y ((h.rightPerm y).symm x) = x := (h.rightPerm y).apply_symm_apply x

/-- Etingof--Schedler--Soloviev characterization of involutivity for a left non-degenerate map. -/
theorem IsLeftNondegenerate.involutive_iff_ybeRight (h : IsLeftNondegenerate r) :
    Function.Involutive r ↔ ∀ x y : X, ybeRight r y x = (h.leftPerm (ybeLeft r x y)).symm x := by
  refine ⟨fun hI x y ↦ (h.leftPerm (ybeLeft r x y)).injective
    ((congr_arg Prod.fst (hI (x, y))).trans
      (h.ybeLeft_leftPerm_symm_apply (ybeLeft r x y) x).symm), fun hr ⟨x, y⟩ ↦ Prod.ext ?_ ?_⟩
  · change ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x
    rw [hr x y, h.ybeLeft_leftPerm_symm_apply]
  · change ybeRight r (ybeRight r y x) (ybeLeft r x y) = y
    have hu : ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := by
      rw [hr x y, h.ybeLeft_leftPerm_symm_apply]
    rw [hr (ybeLeft r x y) (ybeRight r y x), hu, h.leftPerm_symm_apply_ybeLeft]
end Perms

/-- Component characterization of involutivity $r^2 = \mathrm{id}_{X \times X}$. -/
theorem involutive_iff_ybeLeft_ybeRight (r : X × X → X × X) :
    Function.Involutive r ↔
      (∀ x y : X, ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x) ∧
        (∀ x y : X, ybeRight r (ybeRight r x y) (ybeLeft r y x) = x) :=
  ⟨fun h ↦ ⟨fun x y ↦ congr_arg Prod.fst (h (x, y)), fun x y ↦ congr_arg Prod.snd (h (y, x))⟩,
    fun ⟨h1, h2⟩ ⟨x, y⟩ ↦ Prod.ext (h1 x y) (h2 y x)⟩

/-- Characterization of left non-degenerate involutive maps via $e : X \to \mathrm{Sym}(X)$. -/
theorem isLeftNondegenerate_and_involutive_iff (r : X × X → X × X) :
    IsLeftNondegenerate r ∧ Function.Involutive r ↔ ∃ e : X → Equiv.Perm X,
      (∀ x y : X, ybeLeft r x y = e x y) ∧ (∀ x y : X, ybeRight r y x = (e (e x y)).symm x) := by
  refine ⟨fun ⟨hL, hI⟩ ↦ ⟨hL.leftPerm, fun _ _ ↦ rfl, fun x y ↦ ?_⟩, fun ⟨e, hL, hR⟩ ↦ ?_⟩
  · simpa only [IsLeftNondegenerate.leftPerm_apply, ybeLeft_apply] using
      hL.involutive_iff_ybeRight.mp hI x y
  · have hL' : IsLeftNondegenerate r := fun x ↦ (funext (hL x)) ▸ (e x).bijective
    have he_eq : ∀ x, hL'.leftPerm x = e x := fun x ↦ Equiv.ext (hL x)
    refine ⟨hL', hL'.involutive_iff_ybeRight.mpr fun x y ↦ ?_⟩; rw [hR x y, hL x y, he_eq]

/-- Three-component characterization of braid solutions via $\lambda_x$ and $\rho_y$. -/
theorem isYBESolution_iff_ybeLeft_ybeRight (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X, ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) =
        ybeLeft r x (ybeLeft r y z)) ∧
      (∀ x y z : X, ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
        ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y)) ∧
      (∀ x y z : X, ybeRight r z (ybeRight r y x) =
        ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) := by
  rw [isYBESolution_iff_forall]
  simp only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y z ↦ (h x y z).2.1, fun x y z ↦ (h x y z).2.2⟩,
    fun ⟨h1, h2, h3⟩ x y z ↦ ⟨h1 x y z, h2 x y z, h3 x y z⟩⟩

/-- Rump's cycle identity for $\sigma_x = \lambda_x^{-1}$ from the Cedó--Jespers--Okniński law. -/
theorem IsLeftNondegenerate.cycle_eq_leftPerm_symm {r : X × X → X × X} (hL : IsLeftNondegenerate r)
    (hc : ∀ x y : X, ybeLeft r x ∘ ybeLeft r ((hL.leftPerm x).symm y) =
      ybeLeft r y ∘ ybeLeft r ((hL.leftPerm y).symm x)) (x y z : X) :
    (hL.leftPerm ((hL.leftPerm x).symm y)).symm ((hL.leftPerm x).symm z) =
      (hL.leftPerm ((hL.leftPerm y).symm x)).symm ((hL.leftPerm y).symm z) := by
  have hinv := congr_arg Inv.inv (show hL.leftPerm x * hL.leftPerm ((hL.leftPerm x).symm y) =
    hL.leftPerm y * hL.leftPerm ((hL.leftPerm y).symm x) from Equiv.ext (congr_fun (hc x y)))
  rw [mul_inv_rev, mul_inv_rev] at hinv
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def] using
    Equiv.congr_fun hinv z

/-- Cedó--Jespers--Okniński characterization of left non-degenerate involutive braid solutions. -/
theorem IsLeftNondegenerate.isYBESolution_iff_of_involutive {r : X × X → X × X}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) :
    IsYBESolution r ↔ ∀ x y : X,
      ybeLeft r x ∘ ybeLeft r ((hL.leftPerm x).symm y) =
        ybeLeft r y ∘ ybeLeft r ((hL.leftPerm y).symm x) := by
  have hR := hL.involutive_iff_ybeRight.mp hI
  refine ⟨fun hybe x y ↦ funext fun z ↦ ?_, fun hc ↦ ?_⟩
  · have hxy := ((isYBESolution_iff_ybeLeft_ybeRight r).mp hybe).1 x ((hL.leftPerm x).symm y) z
    rw [hL.ybeLeft_leftPerm_symm_apply, hR x ((hL.leftPerm x).symm y),
      hL.ybeLeft_leftPerm_symm_apply] at hxy; exact hxy.symm
  · let cs : CycleSet X := ⟨fun x ↦ (hL.leftPerm x).symm, hL.cycle_eq_leftPerm_symm hc⟩
    have hr_eq : @CycleSet.toYBE X cs = r :=
      funext fun ⟨x, y⟩ ↦ Prod.ext ((hL.leftPerm x).symm_symm_apply y) (hR x y).symm
    rw [← hr_eq]; exact @CycleSet.isYBESolution_toYBE X cs

/-- Combined characterization of left non-degenerate involutive set-theoretic braid solutions. -/
theorem isLeftNondegenerate_and_involutive_and_isYBESolution_iff (r : X × X → X × X) :
    IsLeftNondegenerate r ∧ Function.Involutive r ∧ IsYBESolution r ↔
      ∃ hL : IsLeftNondegenerate r, Function.Involutive r ∧ ∀ x y : X,
        ybeLeft r x ∘ ybeLeft r ((hL.leftPerm x).symm y) =
          ybeLeft r y ∘ ybeLeft r ((hL.leftPerm y).symm x) :=
  ⟨fun ⟨hL, hI, hY⟩ ↦ ⟨hL, hI, (hL.isYBESolution_iff_of_involutive hI).mp hY⟩,
    fun ⟨hL, hI, hc⟩ ↦ ⟨hL, hI, (hL.isYBESolution_iff_of_involutive hI).mpr hc⟩⟩

/-- Component characterization of quadratic-set morphisms via $\lambda_x$ and $\rho_x$. -/
theorem isSolHom_iff_ybeLeft_and_ybeRight (r : X × X → X × X) (r' : X' × X' → X' × X')
    (f : X → X') : IsSolHom r r' f ↔
      (∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f) ∧
        (∀ x : X, f ∘ ybeRight r x = ybeRight r' (f x) ∘ f) := by
  rw [isSolHom_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ funext fun y ↦ (congr_arg Prod.fst (h x y)).symm,
      fun y ↦ funext fun x ↦ (congr_arg Prod.snd (h x y)).symm⟩,
    fun ⟨h1, h2⟩ x y ↦ Prod.ext (congr_fun (h1 x) y).symm (congr_fun (h2 y) x).symm⟩

/-- For left non-degenerate maps, intertwining $\lambda_x$ is equivalent to $\lambda_x^{-1}$. -/
theorem IsLeftNondegenerate.ybeLeft_comm_iff_leftPerm_symm_comm
    {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hL' : IsLeftNondegenerate r') (f : X → X') :
    (∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f) ↔
      (∀ x : X, f ∘ (hL.leftPerm x).symm = (hL'.leftPerm (f x)).symm ∘ f) := by
  refine ⟨fun h x ↦ funext fun y ↦ (hL'.leftPerm (f x)).injective ?_,
    fun h x ↦ funext fun y ↦ (hL'.leftPerm (f x)).symm.injective ?_⟩
  · have hy := congr_fun (h x) ((hL.leftPerm x).symm y)
    simp only [Function.comp_apply, hL.ybeLeft_leftPerm_symm_apply] at hy
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, IsLeftNondegenerate.leftPerm_apply,
      ybeLeft_apply] using hy.symm
  · have hy := congr_fun (h x) (ybeLeft r x y)
    simp only [Function.comp_apply, hL.leftPerm_symm_apply_ybeLeft] at hy
    simpa only [Function.comp_apply, IsLeftNondegenerate.leftPerm_symm_apply_ybeLeft] using hy.symm

/-- Morphisms of left non-degenerate involutive quadratic sets are detected by $\lambda_x$. -/
theorem IsLeftNondegenerate.isSolHom_iff_ybeLeft {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (f : X → X') :
    IsSolHom r r' f ↔ ∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f := by
  rw [isSolHom_iff_ybeLeft_and_ybeRight]
  refine ⟨And.left, fun h ↦ ⟨h, fun y ↦ funext fun x ↦ ?_⟩⟩; dsimp only [Function.comp_apply]
  have hsymm := (hL.ybeLeft_comm_iff_leftPerm_symm_comm hL' f).mp h
  have hxy : f (ybeLeft r x y) = ybeLeft r' (f x) (f y) := congr_fun (h x) y
  have hinv : f ((hL.leftPerm (ybeLeft r x y)).symm x) =
      (hL'.leftPerm (f (ybeLeft r x y))).symm (f x) := congr_fun (hsymm (ybeLeft r x y)) x
  rw [hL.involutive_iff_ybeRight.mp hI x y, hinv, hxy,
    (hL'.involutive_iff_ybeRight.mp hI' (f x) (f y)).symm]

/-- Morphisms of left non-degenerate involutive quadratic sets are detected by $\lambda_x^{-1}$. -/
theorem IsLeftNondegenerate.isSolHom_iff_leftPerm_symm {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (f : X → X') :
    IsSolHom r r' f ↔ ∀ x : X, f ∘ (hL.leftPerm x).symm = (hL'.leftPerm (f x)).symm ∘ f :=
  (hL.isSolHom_iff_ybeLeft hI hL' hI' f).trans (hL.ybeLeft_comm_iff_leftPerm_symm_comm hL' f)

/-- Four-way `List.TFAE` equivalence for morphisms of left non-degenerate involutive maps. -/
theorem IsLeftNondegenerate.isSolHom_tfae {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (f : X → X') :
    [IsSolHom r r' f,
      (∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f) ∧
        (∀ x : X, f ∘ ybeRight r x = ybeRight r' (f x) ∘ f),
      ∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f,
      ∀ x : X, f ∘ (hL.leftPerm x).symm = (hL'.leftPerm (f x)).symm ∘ f].TFAE := by
  refine List.tfae_of_forall (b := IsSolHom r r' f) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨trivial, (isSolHom_iff_ybeLeft_and_ybeRight r r' f).symm,
    (hL.isSolHom_iff_ybeLeft hI hL' hI' f).symm, (hL.isSolHom_iff_leftPerm_symm hI hL' hI' f).symm⟩
end QuadraticSet
end YangBaxter

/-! ### Section 2: Left Quasigroups and Shcherbacov's Endomorphism-Image Theorem -/

/-- A left quasigroup is a magma `(Q, *)` with left division `ldiv` cancelling on both sides. -/
class LeftQuasigroup (Q : Type*) extends Mul Q where
  /-- Left division `ldiv x y`, the unique solution `z` to `x * z = y`. -/ ldiv : Q → Q → Q
  /-- Left multiplication cancels left division. -/ mul_ldiv_cancel : ∀ x y : Q, x * ldiv x y = y
  /-- Left division cancels left multiplication. -/ ldiv_mul_cancel : ∀ x y : Q, ldiv x (x * y) = y
attribute [simp, grind =] LeftQuasigroup.mul_ldiv_cancel LeftQuasigroup.ldiv_mul_cancel

namespace LeftQuasigroup
/-- Two `LeftQuasigroup` structures on `Q` coincide iff their multiplications agree. -/
@[ext] theorem ext {Q : Type*} {q₁ q₂ : LeftQuasigroup Q}
    (hmul : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q₁.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q q₂.toMul) x y) : q₁ = q₂ := by
  cases q₁ with | @mk tm₁ d₁ hml₁ hlm₁ => cases q₂ with | @mk tm₂ d₂ hml₂ hlm₂ =>
    cases tm₁ with | mk m₁ => cases tm₂ with | mk m₂ =>
      have hm : m₁ = m₂ := funext₂ hmul; subst hm
      have hd : d₁ = d₂ := funext₂ fun x y ↦ by
        have h := hlm₁ x (d₂ x y); change d₁ x (m₁ x (d₂ x y)) = d₂ x y at h
        have h2 : m₁ x (d₂ x y) = y := hml₂ x y; rw [h2] at h; exact h
      subst hd; rfl
section Basic
variable {Q : Type*} [LeftQuasigroup Q]
/-- Left multiplication by `x : Q` packaged as a permutation `Equiv.Perm Q`. -/
def leftMulPerm (x : Q) : Equiv.Perm Q := ⟨(x * ·), ldiv x, ldiv_mul_cancel x, mul_ldiv_cancel x⟩

lemma leftMulPerm_def (x : Q) :
    leftMulPerm x = ⟨(x * ·), ldiv x, ldiv_mul_cancel x, mul_ldiv_cancel x⟩ := rfl

@[simp, grind =] theorem leftMulPerm_apply (x y : Q) : leftMulPerm x y = x * y := rfl

@[simp, grind =] theorem leftMulPerm_symm_apply (x y : Q) : (leftMulPerm x).symm y = ldiv x y := rfl

/-- Left cancellation in a left quasigroup. -/
theorem mul_left_cancel {x y z : Q} (h : x * y = x * z) : y = z := by
  simpa only [ldiv_mul_cancel] using congr_arg (ldiv x) h

/-- Every left quasigroup is left-cancellative. -/
instance instIsLeftCancelMul : IsLeftCancelMul Q where mul_left_cancel _ _ _ := mul_left_cancel

/-- Characterization of `ldiv x y = z` via `x * z = y`. -/
theorem ldiv_eq_iff {x y z : Q} : ldiv x y = z ↔ x * z = y :=
  ⟨fun h ↦ by rw [← h, mul_ldiv_cancel], fun h ↦ by rw [← h, ldiv_mul_cancel]⟩

/-- Characterization of `z = ldiv x y` via `x * z = y`. -/
theorem eq_ldiv_iff {x y z : Q} : z = ldiv x y ↔ x * z = y := eq_comm.trans ldiv_eq_iff
end Basic
end LeftQuasigroup

section Instances
variable {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
/-- Direct product of two left quasigroups with coordinatewise multiplication and left division. -/
instance Prod.instLeftQuasigroup : LeftQuasigroup (Q₁ × Q₂) where
  ldiv p q := (LeftQuasigroup.ldiv p.1 q.1, LeftQuasigroup.ldiv p.2 q.2)
  mul_ldiv_cancel _ _ :=
    Prod.ext (LeftQuasigroup.mul_ldiv_cancel _ _) (LeftQuasigroup.mul_ldiv_cancel _ _)
  ldiv_mul_cancel _ _ :=
    Prod.ext (LeftQuasigroup.ldiv_mul_cancel _ _) (LeftQuasigroup.ldiv_mul_cancel _ _)

@[simp, grind =] theorem Prod.fst_leftQuasigroup_ldiv (p q : Q₁ × Q₂) :
    (LeftQuasigroup.ldiv p q).1 = LeftQuasigroup.ldiv p.1 q.1 := rfl

@[simp, grind =] theorem Prod.snd_leftQuasigroup_ldiv (p q : Q₁ × Q₂) :
    (LeftQuasigroup.ldiv p q).2 = LeftQuasigroup.ldiv p.2 q.2 := rfl
end Instances

/-- Every quasigroup is canonically a left quasigroup. -/
instance (priority := 100) Quasigroup.toLeftQuasigroup {Q : Type*} [Quasigroup Q] :
    LeftQuasigroup Q :=
  { ldiv := Quasigroup.ldiv, mul_ldiv_cancel := Quasigroup.mul_ldiv_cancel,
    ldiv_mul_cancel := Quasigroup.ldiv_mul_cancel }

@[simp] theorem Quasigroup.leftQuasigroup_ldiv_eq {Q : Type*} [Quasigroup Q] (x y : Q) :
    LeftQuasigroup.ldiv x y = Quasigroup.ldiv x y := rfl

/-- Underlying `LeftQuasigroup` of a `YangBaxter.CycleSet`, with $x \cdot y = \sigma_x(y)$. -/
@[instance_reducible] def YangBaxter.CycleSet.toLeftQuasigroup (X : Type*) [YangBaxter.CycleSet X] :
    LeftQuasigroup X where
  mul x y := YangBaxter.CycleSet.sigma x y; ldiv x y := (YangBaxter.CycleSet.sigma x).symm y
  mul_ldiv_cancel x y := (YangBaxter.CycleSet.sigma x).apply_symm_apply y
  ldiv_mul_cancel x y := (YangBaxter.CycleSet.sigma x).symm_apply_apply y

lemma YangBaxter.CycleSet.toLeftQuasigroup_mul (X : Type*) [YangBaxter.CycleSet X] (x y : X) :
    @HMul.hMul X X X (@instHMul X (YangBaxter.CycleSet.toLeftQuasigroup X).toMul) x y =
      YangBaxter.CycleSet.sigma x y := rfl

lemma YangBaxter.CycleSet.toLeftQuasigroup_ldiv (X : Type*) [YangBaxter.CycleSet X] (x y : X) :
    @LeftQuasigroup.ldiv X (YangBaxter.CycleSet.toLeftQuasigroup X) x y =
      (YangBaxter.CycleSet.sigma x).symm y := rfl

/-- Predicate that a magma `(Q, *)` is a left quasigroup: every left translation is bijective. -/
def IsLeftQuasigroup (Q : Type*) [Mul Q] : Prop := ∀ x : Q, Function.Bijective (x * ·)

lemma isLeftQuasigroup_def (Q : Type*) [Mul Q] :
    IsLeftQuasigroup Q = ∀ x : Q, Function.Bijective (x * ·) := rfl

@[simp, grind =] lemma isLeftQuasigroup_iff (Q : Type*) [Mul Q] :
    IsLeftQuasigroup Q ↔ ∀ x : Q, Function.Bijective (x * ·) := Iff.rfl

/-- Predicate that a binary operation `op : X → X → X` defines a left quasigroup. -/
def IsLeftQuasigroupMul {X : Type*} (op : X → X → X) : Prop := ∀ x : X, Function.Bijective (op x)

lemma isLeftQuasigroupMul_def {X : Type*} (op : X → X → X) :
    IsLeftQuasigroupMul op = ∀ x : X, Function.Bijective (op x) := rfl

@[simp, grind =] lemma isLeftQuasigroupMul_iff {X : Type*} (op : X → X → X) :
    IsLeftQuasigroupMul op ↔ ∀ x : X, Function.Bijective (op x) := Iff.rfl

/-- Every `LeftQuasigroup` satisfies `IsLeftQuasigroup`. -/
theorem LeftQuasigroup.isLeftQuasigroup (Q : Type*) [LeftQuasigroup Q] : IsLeftQuasigroup Q :=
  fun x ↦ (LeftQuasigroup.leftMulPerm x).bijective

/-- Construct a `LeftQuasigroup` structure from `IsLeftQuasigroup`. -/
@[instance_reducible] noncomputable def LeftQuasigroup.ofIsLeftQuasigroup {Q : Type*} [Mul Q]
    (h : IsLeftQuasigroup Q) : LeftQuasigroup Q where
  ldiv x y := (Equiv.ofBijective (x * ·) (h x)).symm y
  mul_ldiv_cancel x y := (Equiv.ofBijective (x * ·) (h x)).apply_symm_apply y
  ldiv_mul_cancel x y := (Equiv.ofBijective (x * ·) (h x)).symm_apply_apply y

/-- Every magma homomorphism between left quasigroups preserves left division. -/
@[simp, grind =] theorem MulHom.map_ldiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) (x y : Q₁) : f (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (f x) (f y) :=
  LeftQuasigroup.mul_left_cancel (x := f x) <| by
    rw [← map_mul, LeftQuasigroup.mul_ldiv_cancel, LeftQuasigroup.mul_ldiv_cancel]

namespace LeftQuasigroup
section EndomorphismRange
/-- The range of a magma endomorphism `α : Q →ₙ* Q` is closed under multiplication. -/
theorem range_mul_mem {Q : Type*} [Mul Q] (α : Q →ₙ* Q) {x y : Q}
    (hx : x ∈ Set.range α) (hy : y ∈ Set.range α) : x * y ∈ Set.range α := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a * b, map_mul α a b⟩

/-- Multiplication on `↥(Set.range α)` inherited from a magma endomorphism `α : Q →ₙ* Q`. -/
instance instMulRange {Q : Type*} [Mul Q] (α : Q →ₙ* Q) : Mul ↥(Set.range α) where
  mul x y := ⟨x.val * y.val, range_mul_mem α x.property y.property⟩

@[simp, grind =] lemma coe_range_mul {Q : Type*} [Mul Q] (α : Q →ₙ* Q) (x y : ↥(Set.range α)) :
    ((x * y : ↥(Set.range α)) : Q) = x.val * y.val := rfl

/-- The range of an endomorphism `α : Q →ₙ* Q` of a left quasigroup is closed under `ldiv`. -/
theorem range_ldiv_mem {Q : Type*} [LeftQuasigroup Q] (α : Q →ₙ* Q) {x y : Q}
    (hx : x ∈ Set.range α) (hy : y ∈ Set.range α) : ldiv x y ∈ Set.range α := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨ldiv a b, MulHom.map_ldiv α a b⟩

/-- Shcherbacov's theorem: `↥(Set.range α)` is a left quasigroup for any `α : Q →ₙ* Q`. -/
instance instLeftQuasigroupRange {Q : Type*} [LeftQuasigroup Q] (α : Q →ₙ* Q) :
    LeftQuasigroup ↥(Set.range α) where
  ldiv x y := ⟨ldiv x.val y.val, range_ldiv_mem α x.property y.property⟩
  mul_ldiv_cancel x y := Subtype.ext (mul_ldiv_cancel x.val y.val)
  ldiv_mul_cancel x y := Subtype.ext (ldiv_mul_cancel x.val y.val)

@[simp, grind =] lemma coe_range_ldiv {Q : Type*} [LeftQuasigroup Q] (α : Q →ₙ* Q)
    (x y : ↥(Set.range α)) : ((ldiv x y : ↥(Set.range α)) : Q) = ldiv x.val y.val := rfl

/-- Endomorphism images in left quasigroups satisfy `IsLeftQuasigroup`. -/
theorem isLeftQuasigroup_range {Q : Type*} [LeftQuasigroup Q] (α : Q →ₙ* Q) :
    IsLeftQuasigroup ↥(Set.range α) := isLeftQuasigroup ↥(Set.range α)
end EndomorphismRange
end LeftQuasigroup

private structure ShiftInt where val : ℤ

private instance : Nontrivial ShiftInt :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congr_arg ShiftInt.val h)⟩⟩

private instance : LeftQuasigroup ShiftInt where
  mul _ y := ⟨y.val + 1⟩; ldiv _ y := ⟨y.val - 1⟩
  mul_ldiv_cancel _ y := congr_arg ShiftInt.mk (sub_add_cancel y.val 1)
  ldiv_mul_cancel _ y := congr_arg ShiftInt.mk (add_sub_cancel_right y.val 1)

private structure PredNat where val : ℕ

private instance : Nontrivial PredNat :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ Nat.zero_ne_one (congr_arg PredNat.val h)⟩⟩

private instance : Mul PredNat where mul _ b := ⟨match b.val with | 0 => 0 | k + 1 => k⟩

/-- Surjective `MulHom` from a nontrivial left quasigroup onto a nontrivial non-left-quasigroup. -/
theorem exists_mulHom_surjective_not_isLeftQuasigroup :
    ∃ (Q M : Type) (instQ : LeftQuasigroup Q) (instM : Mul M)
      (f : @MulHom Q M instQ.toMul instM),
      Nontrivial Q ∧ Nontrivial M ∧ Function.Surjective f ∧ ¬ @IsLeftQuasigroup M instM := by
  let f : ShiftInt →ₙ* PredNat :=
    { toFun := fun n ↦ ⟨match n.val with | Int.ofNat _ => 0 | Int.negSucc k => k + 1⟩
      map_mul' := fun _ ↦ fun
        | ⟨Int.ofNat _⟩ => rfl | ⟨Int.negSucc 0⟩ => rfl | ⟨Int.negSucc (_ + 1)⟩ => rfl }
  refine ⟨ShiftInt, PredNat, inferInstance, inferInstance, f, inferInstance, inferInstance,
    fun ⟨m⟩ ↦ ?_, fun hLQ ↦ Nat.zero_ne_one (congr_arg PredNat.val (@(hLQ ⟨0⟩).1 ⟨0⟩ ⟨1⟩ rfl))⟩
  cases m with | zero => exact ⟨⟨Int.ofNat 0⟩, rfl⟩ | succ k => exact ⟨⟨Int.negSucc k⟩, rfl⟩

/-! ### Section 3: $\Delta$-Bijective Magmas and Right Non-Degeneracy Correspondence -/

/-- The diagonal map $\Delta(x, y) = (x \cdot y, y \cdot x)$ of a magma `X`. -/
def magmaDiag (X : Type*) [Mul X] (p : X × X) : X × X := (p.1 * p.2, p.2 * p.1)

lemma magmaDiag_def (X : Type*) [Mul X] (p : X × X) : magmaDiag X p = (p.1 * p.2, p.2 * p.1) := rfl

@[simp, grind =] lemma magmaDiag_apply (X : Type*) [Mul X] (x y : X) :
    magmaDiag X (x, y) = (x * y, y * x) := rfl

/-- Equivariance of `magmaDiag` with respect to `Prod.swap`. -/
theorem magmaDiag_swap (X : Type*) [Mul X] (p : X × X) :
    magmaDiag X p.swap = (magmaDiag X p).swap := rfl

/-- A magma `(X, *)` is $\Delta$-bijective if `(x, y) ↦ (x * y, y * x)` is bijective. -/
class IsDeltaBijective (X : Type*) [Mul X] : Prop where
  /-- Bijectivity of `magmaDiag X`. -/ bijective_magmaDiag : Function.Bijective (magmaDiag X)

/-- Unfolding characterization of `IsDeltaBijective`. -/
theorem isDeltaBijective_iff (X : Type*) [Mul X] :
    IsDeltaBijective X ↔ Function.Bijective (magmaDiag X) :=
  ⟨fun h ↦ h.bijective_magmaDiag, fun h ↦ ⟨h⟩⟩

/-- Predicate that a binary operation `op : X → X → X` is $\Delta$-bijective. -/
def IsDeltaBijectiveMul {X : Type*} (op : X → X → X) : Prop :=
  Function.Bijective (fun p : X × X ↦ (op p.1 p.2, op p.2 p.1))

lemma isDeltaBijectiveMul_def {X : Type*} (op : X → X → X) :
    IsDeltaBijectiveMul op = Function.Bijective (fun p : X × X ↦ (op p.1 p.2, op p.2 p.1)) := rfl

@[simp, grind =] lemma isDeltaBijectiveMul_iff {X : Type*} (op : X → X → X) :
    IsDeltaBijectiveMul op ↔ Function.Bijective (fun p : X × X ↦ (op p.1 p.2, op p.2 p.1)) :=
  Iff.rfl

section DeltaBijective
variable (X : Type*) [Mul X] [IsDeltaBijective X]
/-- Diagonal equivalence $\Delta : X \times X \simeq X \times X$ of a $\Delta$-bijective magma. -/
noncomputable def magmaDiagEquiv : (X × X) ≃ (X × X) :=
  Equiv.ofBijective (magmaDiag X) IsDeltaBijective.bijective_magmaDiag

lemma magmaDiagEquiv_def :
    magmaDiagEquiv X = Equiv.ofBijective (magmaDiag X) IsDeltaBijective.bijective_magmaDiag := rfl

@[simp, grind =] lemma magmaDiagEquiv_apply (x y : X) : magmaDiagEquiv X (x, y) = (x * y, y * x) :=
  rfl

private theorem magmaDiagEquiv_symm_swap (p : X × X) :
    (magmaDiagEquiv X).symm p.swap = ((magmaDiagEquiv X).symm p).swap :=
  (magmaDiagEquiv X).injective <| by
    have h1 := (magmaDiagEquiv X).apply_symm_apply p.swap
    have h2 : magmaDiagEquiv X (((magmaDiagEquiv X).symm p).swap) =
        (magmaDiagEquiv X ((magmaDiagEquiv X).symm p)).swap := rfl
    rw [h1, h2, (magmaDiagEquiv X).apply_symm_apply]

/-- Bonatto's dual operation $x \circ y = (\Delta^{-1}(x, y))_1$ on a $\Delta$-bijective magma. -/
noncomputable def deltaDualOp (x y : X) : X := ((magmaDiagEquiv X).symm (x, y)).1

lemma deltaDualOp_def (x y : X) : deltaDualOp X x y = ((magmaDiagEquiv X).symm (x, y)).1 := rfl

/-- Explicit formula $\Delta^{-1}(x, y) = (x \circ y, y \circ x)$ for the inverse of `magmaDiag`. -/
@[simp, grind =] theorem magmaDiagEquiv_symm_apply (x y : X) :
    (magmaDiagEquiv X).symm (x, y) = (deltaDualOp X x y, deltaDualOp X y x) :=
  Prod.ext rfl (congr_arg Prod.fst (magmaDiagEquiv_symm_swap X (x, y))).symm
end DeltaBijective

/-- First cancellation law $(x \cdot y) \circ (y \cdot x) = x$ for `deltaDualOp`. -/
@[simp, grind =] theorem deltaDualOp_mul_cancel {X : Type*} [Mul X] [IsDeltaBijective X] (x y : X) :
    deltaDualOp X (x * y) (y * x) = x :=
  congr_arg Prod.fst ((magmaDiagEquiv X).symm_apply_apply (x, y))

/-- Second cancellation law $(x \circ y) \cdot (y \circ x) = x$ for `deltaDualOp`. -/
@[simp, grind =] theorem mul_deltaDualOp_cancel {X : Type*} [Mul X] [IsDeltaBijective X] (x y : X) :
    deltaDualOp X x y * deltaDualOp X y x = x := by
  have h := congr_arg Prod.fst ((magmaDiagEquiv X).apply_symm_apply (x, y))
  rwa [magmaDiagEquiv_symm_apply, magmaDiagEquiv_apply] at h

/-- Bonatto's dual-operation characterization of $\Delta$-bijective magmas. -/
theorem isDeltaBijective_iff_exists_dual (X : Type*) [Mul X] :
    IsDeltaBijective X ↔ ∃ circ : X → X → X,
      (∀ x y : X, circ (x * y) (y * x) = x) ∧ (∀ x y : X, circ x y * circ y x = x) :=
  ⟨fun h ↦ ⟨@deltaDualOp X _ h, @deltaDualOp_mul_cancel X _ h, @mul_deltaDualOp_cancel X _ h⟩,
    fun ⟨circ, h1, h2⟩ ↦
      ⟨⟨Function.LeftInverse.injective (g := fun p : X × X ↦ (circ p.1 p.2, circ p.2 p.1))
          fun ⟨x, y⟩ ↦ Prod.ext (h1 x y) (h1 y x),
        Function.RightInverse.surjective (g := fun p : X × X ↦ (circ p.1 p.2, circ p.2 p.1))
          fun ⟨x, y⟩ ↦ Prod.ext (h2 x y) (h2 y x)⟩⟩⟩

/-- Uniqueness of Bonatto's dual operation on a $\Delta$-bijective magma. -/
theorem IsDeltaBijective.existsUnique_dual (X : Type*) [Mul X] [IsDeltaBijective X] :
    ∃! circ : X → X → X,
      (∀ x y : X, circ (x * y) (y * x) = x) ∧ (∀ x y : X, circ x y * circ y x = x) := by
  refine ⟨deltaDualOp X, ⟨deltaDualOp_mul_cancel, mul_deltaDualOp_cancel⟩, fun circ ⟨_, h2⟩ ↦ ?_⟩
  funext x y
  have heq : magmaDiagEquiv X (circ x y, circ y x) = (x, y) := Prod.ext (h2 x y) (h2 y x)
  have hsymm := (magmaDiagEquiv X).symm_apply_eq.mpr heq.symm
  rw [magmaDiagEquiv_symm_apply] at hsymm; exact (congr_arg Prod.fst hsymm).symm

/-- The dual operation `deltaDualOp X` of a $\Delta$-bijective magma is $\Delta$-bijective. -/
theorem isDeltaBijectiveMul_deltaDualOp (X : Type*) [Mul X] [IsDeltaBijective X] :
    IsDeltaBijectiveMul (deltaDualOp X) :=
  ⟨Function.LeftInverse.injective (g := magmaDiag X)
      fun ⟨x, y⟩ ↦ Prod.ext (mul_deltaDualOp_cancel x y) (mul_deltaDualOp_cancel y x),
    Function.RightInverse.surjective (g := magmaDiag X)
      fun ⟨x, y⟩ ↦ Prod.ext (deltaDualOp_mul_cancel x y) (deltaDualOp_mul_cancel y x)⟩

/-- Bonatto's squaring lemma: `x ↦ x * x` is bijective on every $\Delta$-bijective magma. -/
theorem IsDeltaBijective.bijective_sq {X : Type*} [Mul X] [IsDeltaBijective X] :
    Function.Bijective (fun x : X ↦ x * x) :=
  ⟨Function.LeftInverse.injective (g := fun y : X ↦ deltaDualOp X y y)
      fun x ↦ deltaDualOp_mul_cancel x x,
    Function.RightInverse.surjective (g := fun y : X ↦ deltaDualOp X y y)
      fun x ↦ mul_deltaDualOp_cancel x x⟩
namespace LeftQuasigroup
section ToQuad
variable (Q : Type*) [LeftQuasigroup Q]
/-- Canonical left non-degenerate involutive quadratic map `(x, y) ↦ (ldiv x y, ldiv x y * x)`. -/
def toQuad (p : Q × Q) : Q × Q := (ldiv p.1 p.2, ldiv p.1 p.2 * p.1)

lemma toQuad_def (p : Q × Q) : toQuad Q p = (ldiv p.1 p.2, ldiv p.1 p.2 * p.1) := rfl

@[simp, grind =] lemma toQuad_apply (x y : Q) : toQuad Q (x, y) = (ldiv x y, ldiv x y * x) := rfl

/-- `LeftQuasigroup.toQuad Q` is left non-degenerate for every left quasigroup `Q`. -/
theorem isLeftNondegenerate_toQuad : YangBaxter.IsLeftNondegenerate (toQuad Q) :=
  fun x ↦ (leftMulPerm x).symm.bijective

/-- `LeftQuasigroup.toQuad Q` is involutive for every left quasigroup `Q`. -/
theorem involutive_toQuad : Function.Involutive (toQuad Q) := fun ⟨_, _⟩ ↦ by
  simp only [toQuad_apply, ldiv_mul_cancel, mul_ldiv_cancel]

@[simp, grind =] theorem leftPerm_toQuad_symm_apply (x y : Q) :
    ((isLeftNondegenerate_toQuad Q).leftPerm x).symm y = x * y :=
  ((isLeftNondegenerate_toQuad Q).leftPerm x).injective <| by
    rw [Equiv.apply_symm_apply]; exact (ldiv_mul_cancel x y).symm
end ToQuad
end LeftQuasigroup
/-- Canonical `LeftQuasigroup` of a left non-degenerate map ($x \cdot y = \lambda_x^{-1}(y)$). -/
@[instance_reducible] noncomputable def YangBaxter.IsLeftNondegenerate.toLeftQuasigroup
    {X : Type*} {r : X × X → X × X} (hL : YangBaxter.IsLeftNondegenerate r) : LeftQuasigroup X where
  mul x y := (hL.leftPerm x).symm y; ldiv x y := YangBaxter.ybeLeft r x y
  mul_ldiv_cancel x y := hL.leftPerm_symm_apply_ybeLeft x y
  ldiv_mul_cancel x y := hL.ybeLeft_leftPerm_symm_apply x y

lemma YangBaxter.IsLeftNondegenerate.toLeftQuasigroup_mul
    {X : Type*} {r : X × X → X × X} (hL : YangBaxter.IsLeftNondegenerate r) (x y : X) :
    @HMul.hMul X X X (@instHMul X hL.toLeftQuasigroup.toMul) x y = (hL.leftPerm x).symm y := rfl

lemma YangBaxter.IsLeftNondegenerate.toLeftQuasigroup_ldiv
    {X : Type*} {r : X × X → X × X} (hL : YangBaxter.IsLeftNondegenerate r) (x y : X) :
    @LeftQuasigroup.ldiv X hL.toLeftQuasigroup x y = (r (x, y)).1 := rfl

/-- Recovering the original `LeftQuasigroup` from `LeftQuasigroup.toQuad`. -/
@[simp] theorem LeftQuasigroup.toLeftQuasigroup_toQuad (Q : Type*) [inst : LeftQuasigroup Q] :
    (isLeftNondegenerate_toQuad Q).toLeftQuasigroup = inst :=
  LeftQuasigroup.ext fun x y ↦ leftPerm_toQuad_symm_apply Q x y

/-- Recovering a left non-degenerate involutive map `r` from `hL.toLeftQuasigroup`. -/
@[simp] theorem YangBaxter.IsLeftNondegenerate.toQuad_toLeftQuasigroup
    {X : Type*} {r : X × X → X × X} (hL : YangBaxter.IsLeftNondegenerate r)
    (hI : Function.Involutive r) : @LeftQuasigroup.toQuad X hL.toLeftQuasigroup = r :=
  funext fun ⟨x, y⟩ ↦ Prod.ext rfl (hL.involutive_iff_ybeRight.mp hI x y).symm

/-- `LeftQuasigroup.toQuad Q` is right non-degenerate iff `Q` is $\Delta$-bijective. -/
theorem LeftQuasigroup.isRightNondegenerate_toQuad_iff_isDeltaBijective
    (Q : Type*) [LeftQuasigroup Q] :
    YangBaxter.IsRightNondegenerate (toQuad Q) ↔ IsDeltaBijective Q := by
  rw [YangBaxter.isRightNondegenerate_iff, isDeltaBijective_iff]
  let eLdiv : (Q × Q) ≃ (Q × Q) := ⟨fun p ↦ (p.1, ldiv p.1 p.2), fun p ↦ (p.1, p.1 * p.2),
    fun ⟨x, y⟩ ↦ Prod.ext rfl (mul_ldiv_cancel x y),
    fun ⟨x, y⟩ ↦ Prod.ext rfl (ldiv_mul_cancel x y)⟩
  let psi : Q × Q → Q × Q := fun p ↦ (p.2, YangBaxter.ybeRight (toQuad Q) p.2 p.1)
  have hcomp : magmaDiag Q ∘ eLdiv = psi := funext fun ⟨x, y⟩ ↦ Prod.ext (mul_ldiv_cancel x y) rfl
  have hbij_iff : Function.Bijective (magmaDiag Q) ↔ Function.Bijective psi :=
    ⟨fun hm ↦ hcomp ▸ hm.comp eLdiv.bijective, fun hp ↦ by
      have hm : magmaDiag Q = psi ∘ eLdiv.symm := funext fun p ↦ by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          congr_fun hcomp (eLdiv.symm p)
      rw [hm]; exact hp.comp eLdiv.symm.bijective⟩
  rw [hbij_iff]
  refine ⟨fun hR ↦ ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩, fun hpsi y ↦ ⟨?_, fun z ↦ ?_⟩⟩
  · obtain rfl : y₁ = y₂ := congr_arg Prod.fst h
    have hsnd : (psi (x₁, y₁)).2 = (psi (x₂, y₁)).2 := congr_arg Prod.snd h
    exact Prod.ext ((hR y₁).1 hsnd) rfl
  · obtain ⟨x, hx⟩ := (hR y).2 z; exact ⟨(x, y), Prod.ext rfl hx⟩
  · exact fun x₁ x₂ hx ↦
      congr_arg Prod.fst (hpsi.1 (show psi (x₁, y) = psi (x₂, y) from Prod.ext rfl hx))
  · obtain ⟨⟨x, y'⟩, hxy⟩ := hpsi.2 (y, z); obtain rfl : y' = y := congr_arg Prod.fst hxy
    exact ⟨x, congr_arg Prod.snd hxy⟩

/-- A left non-degenerate involutive map `r` is right non-degenerate iff `hL.toLeftQuasigroup` is
$\Delta$-bijective. -/
theorem YangBaxter.IsLeftNondegenerate.isRightNondegenerate_iff_isDeltaBijective
    {X : Type*} {r : X × X → X × X} (hL : YangBaxter.IsLeftNondegenerate r)
    (hI : Function.Involutive r) :
    YangBaxter.IsRightNondegenerate r ↔ @IsDeltaBijective X hL.toLeftQuasigroup.toMul := by
  have h := @LeftQuasigroup.isRightNondegenerate_toQuad_iff_isDeltaBijective X hL.toLeftQuasigroup
  rwa [hL.toQuad_toLeftQuasigroup hI] at h

/-- A left cycle set is $\Delta$-bijective iff it is non-degenerate in Rump's sense. -/
theorem YangBaxter.CycleSet.isDeltaBijective_iff_isNondegenerate
    (X : Type*) [YangBaxter.CycleSet X] :
    @IsDeltaBijective X (YangBaxter.CycleSet.toLeftQuasigroup X).toMul ↔
      YangBaxter.CycleSet.IsNondegenerate X :=
  ⟨fun hD ↦ ⟨@IsDeltaBijective.bijective_sq X (YangBaxter.CycleSet.toLeftQuasigroup X).toMul hD⟩,
    fun hND ↦ (@LeftQuasigroup.isRightNondegenerate_toQuad_iff_isDeltaBijective X
      (YangBaxter.CycleSet.toLeftQuasigroup X)).mp
      (@YangBaxter.CycleSet.bijective_ybeRight_toYBE X _ hND)⟩

/-! ### Section 4: Categories and Mutually Inverse Functors `G` and `S` -/

section Categories
open CategoryTheory
universe u

/-- Bundled category object for a left quasigroup ($\mathsf{QG}$). -/
structure LeftQuasigroupCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Left quasigroup structure on `carrier`. -/ [str : LeftQuasigroup carrier]
attribute [instance] LeftQuasigroupCat.str
namespace LeftQuasigroupCat
/-- Morphisms in `LeftQuasigroupCat` are magma homomorphisms `MulHom`. -/
@[ext] structure Hom (A B : LeftQuasigroupCat.{u}) : Type u where
  /-- Underlying `MulHom`. -/ hom : @MulHom A.carrier B.carrier A.str.toMul B.str.toMul

lemma Hom.ext_apply {A B : LeftQuasigroupCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk hf => cases g with | mk hg => cases hf; cases hg; congr; exact funext h

/-- Category structure on `LeftQuasigroupCat`. -/
instance instCategory : Category.{u} LeftQuasigroupCat.{u} where
  Hom := Hom; id A := ⟨@MulHom.id A.carrier A.str.toMul⟩
  comp {A B C} f g :=
    ⟨@MulHom.comp A.carrier B.carrier C.carrier A.str.toMul B.str.toMul C.str.toMul g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl; comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl

@[simp, grind =] lemma coe_comp_hom {A B C : LeftQuasigroupCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ⇑(f ≫ g).hom = ⇑g.hom ∘ ⇑f.hom := rfl

lemma comp_toFun {A B C : LeftQuasigroupCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl

private lemma eqToHom_toFun {A B : LeftQuasigroupCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl
end LeftQuasigroupCat

namespace YangBaxter
/-- Bundled category object for a left non-degenerate involutive quadratic set ($\mathsf{QS}$). -/
structure LNDIQuadCat : Type (u + 1) where
  /-- Underlying set. -/ carrier : Type u
  /-- Quadratic map. -/ sol : carrier × carrier → carrier × carrier
  /-- Left non-degeneracy of `sol`. -/ isLeftNondegenerate : IsLeftNondegenerate sol
  /-- Involutivity of `sol`. -/ involutive : Function.Involutive sol
namespace LNDIQuadCat
/-- Morphisms in `YangBaxter.LNDIQuadCat` are quadratic-set homomorphisms `IsSolHom`. -/
@[ext] structure Hom (A B : LNDIQuadCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility with `sol`. -/ isSolHom' : IsSolHom A.sol B.sol toFun

/-- Category structure on `YangBaxter.LNDIQuadCat`. -/
instance instCategory : Category.{u} LNDIQuadCat.{u} where
  Hom := Hom; id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl; comp_id _ := Hom.ext rfl; assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma comp_toFun {A B C : LNDIQuadCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma eqToHom_toFun {A B : LNDIQuadCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X} {hL₁ : IsLeftNondegenerate r₁}
    {hI₁ : Function.Involutive r₁} {hL₂ : IsLeftNondegenerate r₂} {hI₂ : Function.Involutive r₂}
    (h : r₁ = r₂) : mk X r₁ hL₁ hI₁ = mk X r₂ hL₂ hI₂ := by subst h; rfl
end LNDIQuadCat

/-- Functor $G : \mathsf{QS} \to \mathsf{QG}$ with $x \cdot y = \lambda_x^{-1}(y)$. -/
noncomputable def lndiQuadToLeftQuasigroup : LNDIQuadCat.{u} ⥤ LeftQuasigroupCat.{u} where
  obj A := @LeftQuasigroupCat.mk A.carrier A.isLeftNondegenerate.toLeftQuasigroup
  map {A B} f := ⟨@MulHom.mk A.carrier B.carrier A.isLeftNondegenerate.toLeftQuasigroup.toMul
    B.isLeftNondegenerate.toLeftQuasigroup.toMul f.toFun fun x y ↦ congr_fun
      ((A.isLeftNondegenerate.isSolHom_iff_leftPerm_symm A.involutive
        B.isLeftNondegenerate B.involutive f.toFun).mp f.isSolHom' x) y⟩
  map_id _ := LeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := LeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{QG} \to \mathsf{QS}$ sending $Q$ to $(Q, \mathrm{toQuad}(Q))$. -/
def leftQuasigroupToLNDIQuad : LeftQuasigroupCat.{u} ⥤ LNDIQuadCat.{u} where
  obj Q := ⟨Q.carrier, LeftQuasigroup.toQuad Q.carrier,
    LeftQuasigroup.isLeftNondegenerate_toQuad Q.carrier,
    LeftQuasigroup.involutive_toQuad Q.carrier⟩
  map f := ⟨f.hom.toFun, (isSolHom_iff_ybeLeft_and_ybeRight _ _ f.hom).mpr
    ⟨fun x ↦ funext fun y ↦ MulHom.map_ldiv f.hom x y, fun y ↦ funext fun x ↦ by
      change f.hom (LeftQuasigroup.ldiv x y * x) =
        LeftQuasigroup.ldiv (f.hom x) (f.hom y) * f.hom x
      rw [map_mul, MulHom.map_ldiv]⟩⟩
  map_id _ := LNDIQuadCat.Hom.ext rfl; map_comp _ _ := LNDIQuadCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{QS}}$ on `LNDIQuadCat`. -/
theorem lndiQuadToLeftQuasigroup_comp_leftQuasigroupToLNDIQuad :
    lndiQuadToLeftQuasigroup.{u} ⋙ leftQuasigroupToLNDIQuad.{u} = 𝟭 LNDIQuadCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, hL, hI⟩ ↦ LNDIQuadCat.mk_eq_mk (hL.toQuad_toLeftQuasigroup hI))
    fun _ _ _ ↦ LNDIQuadCat.Hom.ext <| funext fun _ ↦ by
      simp only [LNDIQuadCat.comp_toFun, Function.comp_apply, LNDIQuadCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{QG}}$ on `LeftQuasigroupCat`. -/
theorem leftQuasigroupToLNDIQuad_comp_lndiQuadToLeftQuasigroup :
    leftQuasigroupToLNDIQuad.{u} ⋙ lndiQuadToLeftQuasigroup.{u} = 𝟭 LeftQuasigroupCat.{u} :=
  CategoryTheory.Functor.ext
    (fun Q ↦ by cases Q with | @mk X inst =>
      exact congr_arg (@LeftQuasigroupCat.mk X) (@LeftQuasigroup.toLeftQuasigroup_toQuad X inst))
    fun _ _ _ ↦ LeftQuasigroupCat.Hom.ext_apply fun _ ↦ by
      simp only [LeftQuasigroupCat.comp_toFun, Function.comp_apply,
        LeftQuasigroupCat.eqToHom_toFun, Functor.id_map]; rfl

/-- Equivalence of categories $\mathsf{QS} \simeq \mathsf{QG}$. -/
noncomputable def lndiQuadEquivLeftQuasigroup : LNDIQuadCat.{u} ≌ LeftQuasigroupCat.{u} :=
  CategoryTheory.Equivalence.mk lndiQuadToLeftQuasigroup leftQuasigroupToLNDIQuad
    (eqToIso lndiQuadToLeftQuasigroup_comp_leftQuasigroupToLNDIQuad.symm)
    (eqToIso leftQuasigroupToLNDIQuad_comp_lndiQuadToLeftQuasigroup)

/-- Bundled left non-degenerate involutive braid solution ($\mathsf{S}_{\mathrm{ybe}}$). -/
structure LNDIBraidCat : Type (u + 1) where
  /-- Underlying set. -/ carrier : Type u
  /-- Braid map. -/ sol : carrier × carrier → carrier × carrier
  /-- Left non-degeneracy of `sol`. -/ isLeftNondegenerate : IsLeftNondegenerate sol
  /-- Involutivity of `sol`. -/ involutive : Function.Involutive sol
  /-- Proof of `IsYBESolution`. -/ isYBE : IsYBESolution sol
namespace LNDIBraidCat
/-- Morphisms in `YangBaxter.LNDIBraidCat` are solution homomorphisms `IsSolHom`. -/
@[ext] structure Hom (A B : LNDIBraidCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility with `sol`. -/ isSolHom' : IsSolHom A.sol B.sol toFun

/-- Category structure on `YangBaxter.LNDIBraidCat`. -/
instance instCategory : Category.{u} LNDIBraidCat.{u} where
  Hom := Hom; id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl; comp_id _ := Hom.ext rfl; assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma comp_toFun {A B C : LNDIBraidCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma eqToHom_toFun {A B : LNDIBraidCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X} {hL₁ : IsLeftNondegenerate r₁}
    {hI₁ : Function.Involutive r₁} {hY₁ : IsYBESolution r₁} {hL₂ : IsLeftNondegenerate r₂}
    {hI₂ : Function.Involutive r₂} {hY₂ : IsYBESolution r₂} (h : r₁ = r₂) :
    mk X r₁ hL₁ hI₁ hY₁ = mk X r₂ hL₂ hI₂ hY₂ := by subst h; rfl
end LNDIBraidCat
/-- Full subcategory inclusion functor $\mathsf{S}_{\mathrm{ybe}} \hookrightarrow \mathsf{QS}$. -/
def lndiBraidToLNDIQuad : LNDIBraidCat.{u} ⥤ LNDIQuadCat.{u} where
  obj A := ⟨A.carrier, A.sol, A.isLeftNondegenerate, A.involutive⟩; map f := ⟨f.toFun, f.isSolHom'⟩
  map_id _ := LNDIQuadCat.Hom.ext rfl; map_comp _ _ := LNDIQuadCat.Hom.ext rfl

private def lndiBraidToLNDIQuadFF : lndiBraidToLNDIQuad.{u}.FullyFaithful :=
  ⟨fun f ↦ ⟨f.toFun, f.isSolHom'⟩, fun _ ↦ LNDIQuadCat.Hom.ext rfl,
    fun _ ↦ LNDIBraidCat.Hom.ext rfl⟩

/-- `YangBaxter.lndiBraidToLNDIQuad` is full. -/
instance : lndiBraidToLNDIQuad.{u}.Full := lndiBraidToLNDIQuadFF.full

/-- `YangBaxter.lndiBraidToLNDIQuad` is faithful. -/
instance : lndiBraidToLNDIQuad.{u}.Faithful := lndiBraidToLNDIQuadFF.faithful

/-- Bundled category object for a Rump left cycle set ($\mathsf{CS}$). -/
structure CycleSetCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Cycle set structure on `carrier`. -/ [str : CycleSet carrier]
attribute [instance] CycleSetCat.str
namespace CycleSetCat
/-- Morphisms in `YangBaxter.CycleSetCat` are cycle set homomorphisms `CycleSetHom`. -/
@[ext] structure Hom (A B : CycleSetCat.{u}) : Type u where
  /-- Underlying `CycleSetHom`. -/ hom : @CycleSetHom A.carrier B.carrier A.str B.str

lemma Hom.ext_apply {A B : CycleSetCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk hf => cases g with | mk hg => cases hf; cases hg; congr; exact funext h

/-- Category structure on `YangBaxter.CycleSetCat`. -/
instance instCategory : Category.{u} CycleSetCat.{u} where
  Hom := Hom; id A := ⟨@CycleSetHom.id A.carrier A.str⟩
  comp {A B C} f g :=
    ⟨@CycleSetHom.comp A.carrier B.carrier C.carrier A.str B.str C.str g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl; comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl

@[simp, grind =] lemma coe_comp_hom {A B C : CycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ⇑(f ≫ g).hom = ⇑g.hom ∘ ⇑f.hom := rfl

lemma comp_toFun {A B C : CycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl

private lemma eqToHom_toFun {A B : CycleSetCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl
end CycleSetCat
/-- Full subcategory inclusion functor $\mathsf{CS} \hookrightarrow \mathsf{QG}$. -/
def cycleSetToLeftQuasigroup : CycleSetCat.{u} ⥤ LeftQuasigroupCat.{u} where
  obj C := @LeftQuasigroupCat.mk C.carrier (CycleSet.toLeftQuasigroup C.carrier)
  map {C₁ C₂} f := ⟨@MulHom.mk C₁.carrier C₂.carrier (CycleSet.toLeftQuasigroup C₁.carrier).toMul
    (CycleSet.toLeftQuasigroup C₂.carrier).toMul f.hom.toFun f.hom.map_sigma⟩
  map_id _ := LeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := LeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

private def cycleSetToLeftQuasigroupFF : cycleSetToLeftQuasigroup.{u}.FullyFaithful :=
  ⟨fun {C₁ C₂} f ↦
      ⟨@CycleSetHom.mk C₁.carrier C₂.carrier C₁.str C₂.str f.hom.toFun f.hom.map_mul'⟩,
    fun _ ↦ LeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl,
    fun _ ↦ CycleSetCat.Hom.ext_apply fun _ ↦ rfl⟩

/-- `YangBaxter.cycleSetToLeftQuasigroup` is full. -/
instance : cycleSetToLeftQuasigroup.{u}.Full := cycleSetToLeftQuasigroupFF.full

/-- `YangBaxter.cycleSetToLeftQuasigroup` is faithful. -/
instance : cycleSetToLeftQuasigroup.{u}.Faithful := cycleSetToLeftQuasigroupFF.faithful

/-- Cycle set structure associated to a left non-degenerate involutive braid solution. -/
@[instance_reducible] noncomputable def IsLeftNondegenerate.toCycleSet {X : Type*}
    {r : X × X → X × X} (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hY : IsYBESolution r) : CycleSet X where
  sigma x := (hL.leftPerm x).symm
  cycle_eq := hL.cycle_eq_leftPerm_symm ((hL.isYBESolution_iff_of_involutive hI).mp hY)

/-- Functor $G : \mathsf{S}_{\mathrm{ybe}} \to \mathsf{CS}$ with $\sigma_x = \lambda_x^{-1}$. -/
noncomputable def lndiBraidToCycleSet : LNDIBraidCat.{u} ⥤ CycleSetCat.{u} where
  obj A := @CycleSetCat.mk A.carrier (A.isLeftNondegenerate.toCycleSet A.involutive A.isYBE)
  map {A B} f := ⟨@CycleSetHom.mk A.carrier B.carrier
    (A.isLeftNondegenerate.toCycleSet A.involutive A.isYBE)
    (B.isLeftNondegenerate.toCycleSet B.involutive B.isYBE) f.toFun fun x y ↦ congr_fun
      ((A.isLeftNondegenerate.isSolHom_iff_leftPerm_symm A.involutive
        B.isLeftNondegenerate B.involutive f.toFun).mp f.isSolHom' x) y⟩
  map_id _ := CycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := CycleSetCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{CS} \to \mathsf{S}_{\mathrm{ybe}}$ sending $X$ to `CycleSet.toYBE X`. -/
def cycleSetToLNDIBraid : CycleSetCat.{u} ⥤ LNDIBraidCat.{u} where
  obj C := ⟨C.carrier, CycleSet.toYBE C.carrier, CycleSet.bijective_ybeLeft_toYBE,
    CycleSet.toYBE_involutive, CycleSet.isYBESolution_toYBE⟩
  map f := ⟨f.hom.toFun, (isSolHom_iff_ybeLeft_and_ybeRight _ _ f.hom).mpr
    ⟨fun x ↦ funext fun y ↦ f.hom.map_sigma_symm x y, fun y ↦ funext fun x ↦ by
      change f.hom (CycleSet.sigma ((CycleSet.sigma x).symm y) x) =
        CycleSet.sigma ((CycleSet.sigma (f.hom x)).symm (f.hom y)) (f.hom x)
      rw [f.hom.map_sigma, f.hom.map_sigma_symm]⟩⟩
  map_id _ := LNDIBraidCat.Hom.ext rfl; map_comp _ _ := LNDIBraidCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{S}_{\mathrm{ybe}}}$. -/
theorem lndiBraidToCycleSet_comp_cycleSetToLNDIBraid :
    lndiBraidToCycleSet.{u} ⋙ cycleSetToLNDIBraid.{u} = 𝟭 LNDIBraidCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, hL, hI, _⟩ ↦ LNDIBraidCat.mk_eq_mk <| funext fun ⟨x, y⟩ ↦
      Prod.ext ((hL.leftPerm x).symm_symm_apply y) (hL.involutive_iff_ybeRight.mp hI x y).symm)
    fun _ _ _ ↦ LNDIBraidCat.Hom.ext <| funext fun _ ↦ by
      simp only [LNDIBraidCat.comp_toFun, Function.comp_apply, LNDIBraidCat.eqToHom_toFun,
        Functor.id_map]; rfl

private theorem toCycleSet_toYBE (X : Type*) [inst : CycleSet X] :
    IsLeftNondegenerate.toCycleSet (@CycleSet.bijective_ybeLeft_toYBE X inst)
      (@CycleSet.toYBE_involutive X inst) (@CycleSet.isYBESolution_toYBE X inst) = inst := by
  refine CycleSet.ext fun x y ↦ ?_
  let hL : IsLeftNondegenerate (@CycleSet.toYBE X inst) := @CycleSet.bijective_ybeLeft_toYBE X inst
  exact (hL.leftPerm x).injective <| (hL.ybeLeft_leftPerm_symm_apply x y).trans
    ((@CycleSet.sigma X inst x).symm_apply_apply y).symm

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{CS}}$ on `CycleSetCat`. -/
theorem cycleSetToLNDIBraid_comp_lndiBraidToCycleSet :
    cycleSetToLNDIBraid.{u} ⋙ lndiBraidToCycleSet.{u} = 𝟭 CycleSetCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by
      cases C with | @mk X inst => exact congr_arg (@CycleSetCat.mk X) (@toCycleSet_toYBE X inst))
    fun _ _ _ ↦ CycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [CycleSetCat.comp_toFun, Function.comp_apply, CycleSetCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Equivalence of categories $\mathsf{S}_{\mathrm{ybe}} \simeq \mathsf{CS}$. -/
noncomputable def lndiBraidEquivCycleSet : LNDIBraidCat.{u} ≌ CycleSetCat.{u} :=
  CategoryTheory.Equivalence.mk lndiBraidToCycleSet cycleSetToLNDIBraid
    (eqToIso lndiBraidToCycleSet_comp_cycleSetToLNDIBraid.symm)
    (eqToIso cycleSetToLNDIBraid_comp_lndiBraidToCycleSet)

/-- Bundled non-degenerate involutive braid solution ($\mathsf{ndiS}_{\mathrm{ybe}}$). -/
structure NDIBraidCat : Type (u + 1) where
  /-- Underlying set. -/ carrier : Type u
  /-- Braid map. -/ sol : carrier × carrier → carrier × carrier
  /-- Non-degeneracy of `sol`. -/ isLeftRightNondegenerate : IsLeftRightNondegenerate sol
  /-- Involutivity of `sol`. -/ involutive : Function.Involutive sol
  /-- Proof of `IsYBESolution`. -/ isYBE : IsYBESolution sol
namespace NDIBraidCat
/-- Morphisms in `YangBaxter.NDIBraidCat` are solution homomorphisms `IsSolHom`. -/
@[ext] structure Hom (A B : NDIBraidCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility with `sol`. -/ isSolHom' : IsSolHom A.sol B.sol toFun

/-- Category structure on `YangBaxter.NDIBraidCat`. -/
instance instCategory : Category.{u} NDIBraidCat.{u} where
  Hom := Hom; id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl; comp_id _ := Hom.ext rfl; assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma comp_toFun {A B C : NDIBraidCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma eqToHom_toFun {A B : NDIBraidCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X}
    {hLR₁ : IsLeftRightNondegenerate r₁} {hI₁ : Function.Involutive r₁} {hY₁ : IsYBESolution r₁}
    {hLR₂ : IsLeftRightNondegenerate r₂} {hI₂ : Function.Involutive r₂} {hY₂ : IsYBESolution r₂}
    (h : r₁ = r₂) : mk X r₁ hLR₁ hI₁ hY₁ = mk X r₂ hLR₂ hI₂ hY₂ := by subst h; rfl
end NDIBraidCat
/-- Inclusion functor $\mathsf{ndiS}_{\mathrm{ybe}} \hookrightarrow \mathsf{S}_{\mathrm{ybe}}$. -/
def ndiBraidToLNDIBraid : NDIBraidCat.{u} ⥤ LNDIBraidCat.{u} where
  obj A := ⟨A.carrier, A.sol, A.isLeftRightNondegenerate.1, A.involutive, A.isYBE⟩
  map f := ⟨f.toFun, f.isSolHom'⟩
  map_id _ := LNDIBraidCat.Hom.ext rfl; map_comp _ _ := LNDIBraidCat.Hom.ext rfl

private def ndiBraidToLNDIBraidFF : ndiBraidToLNDIBraid.{u}.FullyFaithful :=
  ⟨fun f ↦ ⟨f.toFun, f.isSolHom'⟩, fun _ ↦ LNDIBraidCat.Hom.ext rfl,
    fun _ ↦ NDIBraidCat.Hom.ext rfl⟩

/-- `YangBaxter.ndiBraidToLNDIBraid` is full. -/
instance : ndiBraidToLNDIBraid.{u}.Full := ndiBraidToLNDIBraidFF.full

/-- `YangBaxter.ndiBraidToLNDIBraid` is faithful. -/
instance : ndiBraidToLNDIBraid.{u}.Faithful := ndiBraidToLNDIBraidFF.faithful

/-- Full subcategory inclusion $\mathsf{ndiS}_{\mathrm{ybe}} \hookrightarrow \mathsf{QS}$. -/
def ndiBraidToLNDIQuad : NDIBraidCat.{u} ⥤ LNDIQuadCat.{u} :=
  ndiBraidToLNDIBraid.{u} ⋙ lndiBraidToLNDIQuad.{u}

/-- `YangBaxter.ndiBraidToLNDIQuad` is full. -/
instance : ndiBraidToLNDIQuad.{u}.Full := (ndiBraidToLNDIBraidFF.comp lndiBraidToLNDIQuadFF).full

/-- `YangBaxter.ndiBraidToLNDIQuad` is faithful. -/
instance : ndiBraidToLNDIQuad.{u}.Faithful :=
  (ndiBraidToLNDIBraidFF.comp lndiBraidToLNDIQuadFF).faithful

/-- Bundled object for a non-degenerate ($\Delta$-bijective) cycle set ($\mathsf{ndCS}$). -/
structure NDCycleSetCat : Type (u + 1) where
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Cycle set structure on `carrier`. -/ [str : CycleSet carrier]
  /-- Non-degeneracy of `carrier`. -/ [isNondegenerate : CycleSet.IsNondegenerate carrier]
attribute [instance] NDCycleSetCat.str NDCycleSetCat.isNondegenerate
namespace NDCycleSetCat
/-- Morphisms in `YangBaxter.NDCycleSetCat` are cycle set homomorphisms `CycleSetHom`. -/
@[ext] structure Hom (A B : NDCycleSetCat.{u}) : Type u where
  /-- Underlying `CycleSetHom`. -/ hom : @CycleSetHom A.carrier B.carrier A.str B.str

lemma Hom.ext_apply {A B : NDCycleSetCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk hf => cases g with | mk hg => cases hf; cases hg; congr; exact funext h

/-- Category structure on `YangBaxter.NDCycleSetCat`. -/
instance instCategory : Category.{u} NDCycleSetCat.{u} where
  Hom := Hom; id A := ⟨@CycleSetHom.id A.carrier A.str⟩
  comp {A B C} f g :=
    ⟨@CycleSetHom.comp A.carrier B.carrier C.carrier A.str B.str C.str g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl; comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl

@[simp, grind =] lemma coe_comp_hom {A B C : NDCycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ⇑(f ≫ g).hom = ⇑g.hom ∘ ⇑f.hom := rfl

lemma comp_toFun {A B C : NDCycleSetCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl

private lemma eqToHom_toFun {A B : NDCycleSetCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {s₁ s₂ : CycleSet X}
    {nd₁ : @CycleSet.IsNondegenerate X s₁} {nd₂ : @CycleSet.IsNondegenerate X s₂}
    (h : s₁ = s₂) : @mk X s₁ nd₁ = @mk X s₂ nd₂ := by subst h; rfl
end NDCycleSetCat
/-- Full subcategory inclusion $\mathsf{ndCS} \hookrightarrow \mathsf{CS}$. -/
def ndCycleSetToCycleSet : NDCycleSetCat.{u} ⥤ CycleSetCat.{u} where
  obj C := @CycleSetCat.mk C.carrier C.str; map f := ⟨f.hom⟩
  map_id _ := CycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := CycleSetCat.Hom.ext_apply fun _ ↦ rfl

private def ndCycleSetToCycleSetFF : ndCycleSetToCycleSet.{u}.FullyFaithful :=
  ⟨fun f ↦ ⟨f.hom⟩, fun _ ↦ CycleSetCat.Hom.ext_apply fun _ ↦ rfl,
    fun _ ↦ NDCycleSetCat.Hom.ext_apply fun _ ↦ rfl⟩

/-- `YangBaxter.ndCycleSetToCycleSet` is full. -/
instance : ndCycleSetToCycleSet.{u}.Full := ndCycleSetToCycleSetFF.full

/-- `YangBaxter.ndCycleSetToCycleSet` is faithful. -/
instance : ndCycleSetToCycleSet.{u}.Faithful := ndCycleSetToCycleSetFF.faithful

/-- Full subcategory inclusion $\mathsf{ndCS} \hookrightarrow \mathsf{QG}$. -/
def ndCycleSetToLeftQuasigroup : NDCycleSetCat.{u} ⥤ LeftQuasigroupCat.{u} :=
  ndCycleSetToCycleSet.{u} ⋙ cycleSetToLeftQuasigroup.{u}

/-- `YangBaxter.ndCycleSetToLeftQuasigroup` is full. -/
instance : ndCycleSetToLeftQuasigroup.{u}.Full :=
  (ndCycleSetToCycleSetFF.comp cycleSetToLeftQuasigroupFF).full

/-- `YangBaxter.ndCycleSetToLeftQuasigroup` is faithful. -/
instance : ndCycleSetToLeftQuasigroup.{u}.Faithful :=
  (ndCycleSetToCycleSetFF.comp cycleSetToLeftQuasigroupFF).faithful

/-- Functor $G : \mathsf{ndiS}_{\mathrm{ybe}} \to \mathsf{ndCS}$. -/
noncomputable def ndiBraidToNDCycleSet : NDIBraidCat.{u} ⥤ NDCycleSetCat.{u} where
  obj A :=
    let hL : IsLeftNondegenerate A.sol := A.isLeftRightNondegenerate.1
    @NDCycleSetCat.mk A.carrier (hL.toCycleSet A.involutive A.isYBE)
      ((@CycleSet.isDeltaBijective_iff_isNondegenerate A.carrier
        (hL.toCycleSet A.involutive A.isYBE)).mp
        ((hL.isRightNondegenerate_iff_isDeltaBijective A.involutive).mp
          A.isLeftRightNondegenerate.2))
  map f := ⟨(lndiBraidToCycleSet.map (ndiBraidToLNDIBraid.map f)).hom⟩
  map_id _ := NDCycleSetCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := NDCycleSetCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{ndCS} \to \mathsf{ndiS}_{\mathrm{ybe}}$. -/
def ndCycleSetToNDIBraid : NDCycleSetCat.{u} ⥤ NDIBraidCat.{u} where
  obj C := ⟨C.carrier, CycleSet.toYBE C.carrier,
    ⟨CycleSet.bijective_ybeLeft_toYBE, CycleSet.bijective_ybeRight_toYBE⟩,
    CycleSet.toYBE_involutive, CycleSet.isYBESolution_toYBE⟩
  map f := ⟨(cycleSetToLNDIBraid.map (ndCycleSetToCycleSet.map f)).toFun,
    (cycleSetToLNDIBraid.map (ndCycleSetToCycleSet.map f)).isSolHom'⟩
  map_id _ := NDIBraidCat.Hom.ext rfl; map_comp _ _ := NDIBraidCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{ndiS}_{\mathrm{ybe}}}$. -/
theorem ndiBraidToNDCycleSet_comp_ndCycleSetToNDIBraid :
    ndiBraidToNDCycleSet.{u} ⋙ ndCycleSetToNDIBraid.{u} = 𝟭 NDIBraidCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, hLR, hI, _⟩ ↦
      let hL : IsLeftNondegenerate _ := hLR.1
      NDIBraidCat.mk_eq_mk <| funext fun ⟨x, y⟩ ↦
        Prod.ext ((hL.leftPerm x).symm_symm_apply y) (hL.involutive_iff_ybeRight.mp hI x y).symm)
    fun _ _ _ ↦ NDIBraidCat.Hom.ext <| funext fun _ ↦ by
      simp only [NDIBraidCat.comp_toFun, Function.comp_apply, NDIBraidCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{ndCS}}$ on `NDCycleSetCat`. -/
theorem ndCycleSetToNDIBraid_comp_ndiBraidToNDCycleSet :
    ndCycleSetToNDIBraid.{u} ⋙ ndiBraidToNDCycleSet.{u} = 𝟭 NDCycleSetCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by
      cases C with | @mk X inst _ => exact NDCycleSetCat.mk_eq_mk (@toCycleSet_toYBE X inst))
    fun _ _ _ ↦ NDCycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [NDCycleSetCat.comp_toFun, Function.comp_apply, NDCycleSetCat.eqToHom_toFun,
        Functor.id_map]; rfl

/-- Equivalence of categories $\mathsf{ndiS}_{\mathrm{ybe}} \simeq \mathsf{ndCS}$. -/
noncomputable def ndiBraidEquivNDCycleSet : NDIBraidCat.{u} ≌ NDCycleSetCat.{u} :=
  CategoryTheory.Equivalence.mk ndiBraidToNDCycleSet ndCycleSetToNDIBraid
    (eqToIso ndiBraidToNDCycleSet_comp_ndCycleSetToNDIBraid.symm)
    (eqToIso ndCycleSetToNDIBraid_comp_ndiBraidToNDCycleSet)
end YangBaxter
end Categories

/-! ### Section 5: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses
private structure RightProjInt where val : ℤ

private instance : Nontrivial RightProjInt :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congr_arg RightProjInt.val h)⟩⟩

private instance : Mul RightProjInt where mul _ y := y

/-- Positive witness for `YangBaxter.IsLeftNondegenerate` (also failing `IsRightNondegenerate`). -/
theorem YangBaxter.exists_nontrivial_isLeftNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y),
      Nontrivial Y ∧ IsLeftNondegenerate r ∧ ¬ IsRightNondegenerate r :=
  ⟨Bool, fun p ↦ (p.2, false), inferInstance, fun _ ↦ Function.bijective_id,
    fun h ↦ Bool.noConfusion (@(h false).1 false true rfl)⟩

/-- Negative witness for `YangBaxter.IsLeftNondegenerate` (satisfying `IsRightNondegenerate`). -/
theorem YangBaxter.exists_nontrivial_not_isLeftNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y),
      Nontrivial Y ∧ ¬ IsLeftNondegenerate r ∧ IsRightNondegenerate r :=
  ⟨Bool, fun p ↦ (false, p.1), inferInstance,
    fun h ↦ Bool.noConfusion (@(h false).1 false true rfl), fun _ ↦ Function.bijective_id⟩

/-- Positive witness for `YangBaxter.IsRightNondegenerate` on a nontrivial carrier. -/
theorem YangBaxter.exists_nontrivial_isRightNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsRightNondegenerate r :=
  ⟨ℕ, Prod.swap, inferInstance, fun _ ↦ Function.bijective_id⟩

/-- Negative witness for `YangBaxter.IsRightNondegenerate` on a nontrivial carrier. -/
theorem YangBaxter.exists_nontrivial_not_isRightNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsRightNondegenerate r :=
  ⟨Bool, fun p ↦ (p.2, false), inferInstance,
    fun h ↦ Bool.noConfusion (@(h false).1 false true rfl)⟩

/-- Positive witness for `IsLeftQuasigroup` on a nontrivial carrier. -/
theorem exists_nontrivial_isLeftQuasigroup :
    ∃ (Q : Type) (inst : Mul Q), Nontrivial Q ∧ @IsLeftQuasigroup Q inst :=
  ⟨ShiftInt, inferInstance, inferInstance, LeftQuasigroup.isLeftQuasigroup ShiftInt⟩

/-- Negative witness for `IsLeftQuasigroup` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isLeftQuasigroup :
    ∃ (Q : Type) (inst : Mul Q), Nontrivial Q ∧ ¬ @IsLeftQuasigroup Q inst :=
  ⟨ℕ, inferInstance, inferInstance, fun h ↦ Nat.zero_ne_one (@(h 0).1 0 1 rfl)⟩

/-- Positive witness for `IsDeltaBijective` on a nontrivial carrier. -/
theorem exists_nontrivial_isDeltaBijective :
    ∃ (X : Type) (inst : Mul X), Nontrivial X ∧ @IsDeltaBijective X inst :=
  ⟨RightProjInt, inferInstance, inferInstance, ⟨Prod.swap_bijective⟩⟩

private theorem zmod3_four_eq : ∀ x : ZMod 3, (x + x) + (x + x) = x := by decide

/-- Negative witness for `IsDeltaBijective`: `Multiplicative (ZMod 3)` is a nontrivial left
quasigroup with bijective squaring map, yet fails `IsDeltaBijective`. -/
theorem exists_nontrivial_not_isDeltaBijective :
    ∃ (X : Type) (inst : Mul X),
      Nontrivial X ∧ @IsLeftQuasigroup X inst ∧
        Function.Bijective (fun x : X ↦ @HMul.hMul X X X (@instHMul X inst) x x) ∧
        ¬ @IsDeltaBijective X inst := by
  have hsq : Function.LeftInverse (fun x : Multiplicative (ZMod 3) ↦ x * x)
      (fun x ↦ x * x) := fun x ↦ Multiplicative.toAdd.injective (zmod3_four_eq _)
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    LeftQuasigroup.isLeftQuasigroup _, ⟨hsq.injective, hsq.surjective⟩, fun hD ↦ ?_⟩
  let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 0
  let b : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have hab : magmaDiag (Multiplicative (ZMod 3)) (a, b) =
      magmaDiag (Multiplicative (ZMod 3)) (b, a) := by simp only [magmaDiag_apply, mul_comm]
  exact zero_ne_one (congr_arg Multiplicative.toAdd
    (congr_arg Prod.fst (hD.bijective_magmaDiag.1 hab)))
end Witnesses
