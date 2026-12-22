module

public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Schützenberger Groups of Arbitrary Semigroups

The right Schützenberger stabilizer $P(H_a)$ and its submonoid, the Schützenberger permutation
group $\Gamma(H_a) \le (\mathrm{Perm}(H_a))^{\mathrm{op}}$, simple transitivity of $\Gamma(H_a)$
on $H_a$, the induced group structure $(H_a, \star_h)$ for any basepoint $h \in H_a$ together with
$(H_a, \star_h) \simeq^* \Gamma(H_a)$, identification $\Gamma(H_e) \simeq^* H_e$ at any idempotent
$e \in E(S)$, $\mathcal{H}$-, $\mathcal{L}$-, $\mathcal{R}$-, and $\mathcal{D}$-invariance,
direct-product decomposition on monoids and self-absorbing semigroup elements (with a counterexample
showing necessity of self-absorption for arbitrary semigroups), and `[Nontrivial]` witnesses
including non-idempotent $\mathcal{H}$-classes with nontrivial Schützenberger groups.

## Main declarations

- `Semigroup.schutzenbergerStab`, `Semigroup.mem_schutzenbergerStab_iff`,
  `Semigroup.mem_schutzenbergerStab_iff_exists`,
  `Semigroup.mem_schutzenbergerStab_iff_mulWithOneRight_mem`,
  `Semigroup.schutzenbergerSubmonoid`.
- `Semigroup.schutzenbergerPerm`, `Semigroup.SchutzenbergerGroup`,
  `Semigroup.mem_schutzenbergerGroup_iff`, `Semigroup.schutzenbergerPermOpHom`.
- `Semigroup.existsUnique_schutzenbergerGroup_apply`,
  `Semigroup.schutzenbergerGroup_apply_injective`, `Semigroup.schutzenbergerElt`.
- `Semigroup.schutzenbergerMul`, `Semigroup.schutzenbergerGroupOnH`,
  `Semigroup.schutzenbergerGroupOnHEquiv`.
- `Semigroup.schutzenbergerGroupEquivMaximalSubgroup`,
  `Semigroup.schutzenbergerGroupEquivOfGreenH`,
  `Semigroup.schutzenbergerGroupEquivOfLeftMul`,
  `Semigroup.exists_mulEquiv_schutzenbergerGroup_of_greenL`,
  `Semigroup.schutzenbergerGroupEquivOfRightMul`,
  `Semigroup.exists_mulEquiv_schutzenbergerGroup_of_greenR`,
  `Semigroup.exists_mulEquiv_schutzenbergerGroup_of_greenD`,
  `Semigroup.schutzenbergerGroupProdEquivOfMul`, `Semigroup.schutzenbergerGroupProdEquiv`,
  `Semigroup.schutzenbergerGroupProdEquivOfRegular`,
  `Semigroup.isEmpty_schutzenbergerGroupProdEquiv_pnat_zmod2`.

## References

* Jonas Schmidt, Thomas Schwentick, Till Tantau, Nils Vortmeier, Thomas Zeume, *Work-sensitive
  Dynamic Complexity of Formal Languages*, arXiv:2101.08735 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section
namespace Semigroup

/-! ### 1. The Schützenberger Stabilizer and Submonoid -/
section SchutzenbergerStabilizer
variable {S : Type*} [Semigroup S]

private lemma mulWithOneRight_one (x : S) : mulWithOneRight x (1 : WithOne S) = x := rfl

private lemma mulWithOneRight_coe (x s : S) : mulWithOneRight x (s : WithOne S) = x * s := rfl

private lemma mulWithOneRight_mul (x : S) (u v : WithOne S) :
    mulWithOneRight (mulWithOneRight x u) v = mulWithOneRight x (u * v) :=
  WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneRight, coe_mulWithOneRight,
    mul_assoc])

private lemma mulWithOneLeft_mulWithOneRight (u : WithOne S) (x : S) (v : WithOne S) :
    mulWithOneRight (mulWithOneLeft u x) v = mulWithOneLeft u (mulWithOneRight x v) :=
  WithOne.coe_inj.mp (by simp only [coe_mulWithOneRight, coe_mulWithOneLeft, mul_assoc])

/-- The right Schützenberger stabilizer $P(H_a) = \{u \in S^1 \mid H_a u = H_a\}$. -/
def schutzenbergerStab (a : S) : Set (WithOne S) :=
  {u | (fun x ↦ mulWithOneRight x u) '' greenHClass a = greenHClass a}

/-- Definitional unfolding of `Semigroup.schutzenbergerStab`. -/
lemma schutzenbergerStab_def (a : S) :
    schutzenbergerStab a = {u | (fun x ↦ mulWithOneRight x u) '' greenHClass a = greenHClass a} :=
  rfl

/-- Simp characterization of `Semigroup.schutzenbergerStab`. -/
@[simp, grind =] theorem mem_schutzenbergerStab_iff {a : S} {u : WithOne S} :
    u ∈ schutzenbergerStab a ↔ (fun x ↦ mulWithOneRight x u) '' greenHClass a = greenHClass a :=
  Iff.rfl

/-- $u \in P(H_a)$ iff $H_a u \cap H_a \ne \emptyset$. -/
theorem mem_schutzenbergerStab_iff_exists {a : S} {u : WithOne S} :
    u ∈ schutzenbergerStab a ↔ ∃ x ∈ greenHClass a, mulWithOneRight x u ∈ greenHClass a := by
  refine ⟨fun hu ↦ ⟨a, mem_greenHClass_self a, ?_⟩, fun ⟨x, hx, hxu⟩ ↦ ?_⟩
  · have hmem : mulWithOneRight a u ∈ (fun x ↦ mulWithOneRight x u) '' greenHClass a :=
      Set.mem_image_of_mem _ (mem_greenHClass_self a)
    rwa [mem_schutzenbergerStab_iff.mp hu] at hmem
  · obtain ⟨v, hv⟩ := (hx.greenR.trans hxu.greenR.symm).1
    let e := greenHClassEquivOfRightMul (a := x) (b := mulWithOneRight x u)
      (coe_mulWithOneRight x u).symm hv
    have hHx : greenHClass x = greenHClass a := greenHClass_eq_of_greenH hx
    have hHxu : greenHClass (mulWithOneRight x u) = greenHClass a := greenHClass_eq_of_greenH hxu
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact hHxu ▸ (e ⟨z, hHx.symm ▸ hz⟩).property
    · refine ⟨(e.symm ⟨y, hHxu.symm.subset hy⟩).val,
        hHx.subset (e.symm ⟨y, hHxu.symm.subset hy⟩).property, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hHxu.symm.subset hy⟩)

/-- $u \in P(H_a)$ iff $a u \in H_a$. -/
theorem mem_schutzenbergerStab_iff_mulWithOneRight_mem {a : S} {u : WithOne S} :
    u ∈ schutzenbergerStab a ↔ mulWithOneRight a u ∈ greenHClass a :=
  ⟨fun hu ↦ hu ▸ Set.mem_image_of_mem _ (mem_greenHClass_self a),
    fun ha ↦ mem_schutzenbergerStab_iff_exists.mpr ⟨a, mem_greenHClass_self a, ha⟩⟩

/-- Right multiplication by $u \in P(H_a)$ preserves membership in $H_a$. -/
theorem mulWithOneRight_mem_greenHClass_of_mem {a x : S} {u : WithOne S}
    (hu : u ∈ schutzenbergerStab a) (hx : x ∈ greenHClass a) :
    mulWithOneRight x u ∈ greenHClass a :=
  hu ▸ Set.mem_image_of_mem _ hx

/-- The Schützenberger stabilizer $P(H_a)$ as a `Submonoid` of $S^1$. -/
def schutzenbergerSubmonoid (a : S) : Submonoid (WithOne S) where
  carrier := schutzenbergerStab a
  one_mem' := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
    rw [mulWithOneRight_one]; exact mem_greenHClass_self a)
  mul_mem' {u v} hu hv := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
    rw [← mulWithOneRight_mul]
    exact mulWithOneRight_mem_greenHClass_of_mem hv
      (mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp hu))

/-- Simp characterization of membership in `Semigroup.schutzenbergerSubmonoid`. -/
@[simp, grind =] theorem mem_schutzenbergerSubmonoid_iff {a : S} {u : WithOne S} :
    u ∈ schutzenbergerSubmonoid a ↔ u ∈ schutzenbergerStab a := Iff.rfl

/-- Underlying set of `Semigroup.schutzenbergerSubmonoid`. -/
@[simp] theorem coe_schutzenbergerSubmonoid (a : S) :
    (schutzenbergerSubmonoid a : Set (WithOne S)) = schutzenbergerStab a := rfl

end SchutzenbergerStabilizer

/-! ### 2. The Schützenberger Permutation Group -/
section SchutzenbergerGroupSection
variable {S : Type*} [Semigroup S]

/-- Any stabilizer element $u \in P(H_a)$ admits a right return multiplier $v \in S^1$ with
$a u v = a$. -/
theorem exists_right_inv_of_mem_schutzenbergerStab {a : S} (u : schutzenbergerStab a) :
    ∃ v : WithOne S, WithOne.coe (mulWithOneRight a u.val) * v = WithOne.coe a :=
  (mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp u.property).greenR.2

/-- Right translation permutation $\rho_u \in \mathrm{Perm}(H_a)$ induced by $u \in P(H_a)$. -/
noncomputable def schutzenbergerPerm (a : S) (u : schutzenbergerStab a) :
    Equiv.Perm (greenHClass a) :=
  let hv := (exists_right_inv_of_mem_schutzenbergerStab u).choose_spec
  let e := greenHClassEquivOfRightMul (a := a) (b := mulWithOneRight a u.val)
    (coe_mulWithOneRight a u.val).symm hv
  have hEq : greenHClass (mulWithOneRight a u.val) = greenHClass a :=
    greenHClass_eq_of_greenH (mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp u.property)
  { toFun := fun x ↦ ⟨(e x).val, hEq.subset (e x).property⟩
    invFun := fun y ↦ e.symm ⟨y.val, hEq.symm.subset y.property⟩
    left_inv := fun x ↦ e.left_inv x
    right_inv := fun y ↦ Subtype.ext
      (show (e (e.symm ⟨y.val, hEq.symm.subset y.property⟩)).val = y.val from
        congrArg Subtype.val (e.apply_symm_apply ⟨y.val, hEq.symm.subset y.property⟩)) }

/-- Evaluation of `Semigroup.schutzenbergerPerm` on `x : greenHClass a`. -/
@[simp, grind =] theorem coe_schutzenbergerPerm_apply (a : S) (u : schutzenbergerStab a)
    (x : greenHClass a) :
    ((schutzenbergerPerm a u x : greenHClass a) : S) = mulWithOneRight x.val u.val := rfl

/-- `Semigroup.schutzenbergerPerm` sends `1` to the identity permutation. -/
@[simp] theorem schutzenbergerPerm_one (a : S) :
    schutzenbergerPerm a ⟨1, (schutzenbergerSubmonoid a).one_mem⟩ = 1 :=
  Equiv.ext fun x ↦ Subtype.ext (by
    rw [coe_schutzenbergerPerm_apply, mulWithOneRight_one]; rfl)

/-- `Semigroup.schutzenbergerPerm` reverses multiplication into `Equiv.Perm`. -/
@[simp] theorem schutzenbergerPerm_mul (a : S) (u v : schutzenbergerSubmonoid a) :
    schutzenbergerPerm a
        ⟨(u : WithOne S) * (v : WithOne S),
            (schutzenbergerSubmonoid a).mul_mem u.property v.property⟩ =
      schutzenbergerPerm a ⟨v.val, v.property⟩ * schutzenbergerPerm a ⟨u.val, u.property⟩ :=
  Equiv.ext fun x ↦ Subtype.ext (by
    rw [Equiv.Perm.mul_apply, coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply,
      coe_schutzenbergerPerm_apply, mulWithOneRight_mul])

/-- Right-multiplication recovery for the inverse of `Semigroup.schutzenbergerPerm`. -/
@[simp] theorem mulWithOneRight_coe_schutzenbergerPerm_symm (a : S) (u : schutzenbergerStab a)
    (x : greenHClass a) :
    mulWithOneRight ((schutzenbergerPerm a u).symm x).val u.val = x.val := by
  simpa only [coe_schutzenbergerPerm_apply] using
    congrArg Subtype.val ((schutzenbergerPerm a u).apply_symm_apply x)

/-- The Schützenberger group $\Gamma(H_a) = \{\rho_u^{\mathrm{op}} \mid u \in P(H_a)\} \le
(\mathrm{Perm}(H_a))^{\mathrm{op}}$. -/
noncomputable def SchutzenbergerGroup (a : S) : Subgroup (Equiv.Perm (greenHClass a))ᵐᵒᵖ where
  carrier := {g | ∃ u : schutzenbergerStab a, MulOpposite.op (schutzenbergerPerm a u) = g}
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨⟨u.val * v.val, (schutzenbergerSubmonoid a).mul_mem u.property v.property⟩, ?_⟩
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (schutzenbergerPerm_mul a ⟨u.val, u.property⟩ ⟨v.val, v.property⟩)
  one_mem' := ⟨⟨1, (schutzenbergerSubmonoid a).one_mem⟩,
    congrArg MulOpposite.op (schutzenbergerPerm_one a)⟩
  inv_mem' := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := exists_right_inv_of_mem_schutzenbergerStab u
    have hv_mem : v ∈ schutzenbergerStab a := mem_schutzenbergerStab_iff_exists.mpr
      ⟨mulWithOneRight a u.val, mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp u.property, by
        have heq : mulWithOneRight (mulWithOneRight a u.val) v = a :=
          WithOne.coe_inj.mp ((coe_mulWithOneRight _ v).trans hv)
        rw [heq]; exact mem_greenHClass_self a⟩
    refine ⟨⟨v, hv_mem⟩, ?_⟩
    rw [← MulOpposite.op_inv]
    refine congrArg MulOpposite.op (eq_inv_of_mul_eq_one_left (Equiv.ext fun x ↦ Subtype.ext ?_))
    obtain ⟨s, hs⟩ := x.property.greenL.1
    rw [Equiv.Perm.mul_apply, coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply]
    exact WithOne.coe_inj.mp (by
      rw [coe_mulWithOneRight, coe_mulWithOneRight, ← hs, mul_assoc s, mul_assoc s,
        ← coe_mulWithOneRight a u.val, hv, hs]; rfl)

/-- Simp characterization of membership in `Semigroup.SchutzenbergerGroup`. -/
@[simp, grind =] theorem mem_schutzenbergerGroup_iff {a : S}
    {g : (Equiv.Perm (greenHClass a))ᵐᵒᵖ} :
    g ∈ SchutzenbergerGroup a ↔
      ∃ u : schutzenbergerStab a, MulOpposite.op (schutzenbergerPerm a u) = g :=
  Iff.rfl

/-- Canonical surjective monoid homomorphism $P(H_a) \to^* \Gamma(H_a)$. -/
noncomputable def schutzenbergerPermOpHom (a : S) :
    schutzenbergerSubmonoid a →* SchutzenbergerGroup a where
  toFun u := ⟨MulOpposite.op (schutzenbergerPerm a ⟨u.val, u.property⟩), ⟨⟨u.val, u.property⟩, rfl⟩⟩
  map_one' := Subtype.ext (congrArg MulOpposite.op (schutzenbergerPerm_one a))
  map_mul' u v := Subtype.ext (by
    change MulOpposite.op (schutzenbergerPerm a ⟨(u * v).val, (u * v).property⟩) =
      MulOpposite.op (schutzenbergerPerm a ⟨u.val, u.property⟩) *
        MulOpposite.op (schutzenbergerPerm a ⟨v.val, v.property⟩)
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op
      (by simpa only [Submonoid.coe_mul] using schutzenbergerPerm_mul a u v))

/-- Underlying element of `Semigroup.schutzenbergerPermOpHom`. -/
@[simp, grind =] theorem coe_schutzenbergerPermOpHom (a : S) (u : schutzenbergerSubmonoid a) :
    (schutzenbergerPermOpHom a u : (Equiv.Perm (greenHClass a))ᵐᵒᵖ) =
      MulOpposite.op (schutzenbergerPerm a ⟨u.val, u.property⟩) := rfl

/-- `Semigroup.schutzenbergerPermOpHom` is surjective onto `Semigroup.SchutzenbergerGroup a`. -/
theorem schutzenbergerPermOpHom_surjective (a : S) :
    Function.Surjective (schutzenbergerPermOpHom a) := by
  rintro ⟨_, ⟨u, rfl⟩⟩; exact ⟨⟨u.val, u.property⟩, rfl⟩

end SchutzenbergerGroupSection

/-! ### 3. Simple Transitivity and the Induced Group Operation on $H_a$ -/
section SimpleTransitivityAndGroupOnH
variable {S : Type*} [Semigroup S]

/-- Evaluation at any $x \in H_a$ is injective on $\Gamma(H_a)$. -/
theorem schutzenbergerGroup_apply_injective {a : S} (x : greenHClass a) :
    Function.Injective (fun g : SchutzenbergerGroup a ↦ g.val.unop x) := by
  intro g₁ g₂ hEq
  obtain ⟨u, hu⟩ := g₁.property
  obtain ⟨v, hv⟩ := g₂.property
  refine Subtype.ext
    (hu.symm.trans ((congrArg MulOpposite.op (Equiv.ext fun z ↦ Subtype.ext ?_)).trans hv))
  have hxu : WithOne.coe x.val * u.val = WithOne.coe x.val * v.val := by
    rw [← coe_mulWithOneRight, ← coe_mulWithOneRight, ← coe_schutzenbergerPerm_apply a u x,
      ← coe_schutzenbergerPerm_apply a v x]
    have h1 : (MulOpposite.unop (MulOpposite.op (schutzenbergerPerm a u))) x =
        (MulOpposite.unop (MulOpposite.op (schutzenbergerPerm a v))) x := by
      simpa only [hu, hv] using hEq
    exact congrArg (WithOne.coe ∘ Subtype.val) h1
  obtain ⟨s, hs⟩ := (z.property.greenL.trans x.property.greenL.symm).1
  rw [coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply]
  exact WithOne.coe_inj.mp (by
    rw [coe_mulWithOneRight, coe_mulWithOneRight, ← hs, mul_assoc, mul_assoc, hxu])

/-- $\Gamma(H_a)$ acts simply transitively on $H_a$. -/
theorem existsUnique_schutzenbergerGroup_apply {a : S} (x y : greenHClass a) :
    ∃! g : SchutzenbergerGroup a, g.val.unop x = y := by
  obtain ⟨u, hu⟩ := (y.property.greenR.trans x.property.greenR.symm).1
  have hu_mem : u ∈ schutzenbergerStab a := mem_schutzenbergerStab_iff_exists.mpr
    ⟨x.val, x.property, WithOne.coe_inj.mp ((coe_mulWithOneRight x.val u).trans hu) ▸ y.property⟩
  let g : SchutzenbergerGroup a :=
    ⟨MulOpposite.op (schutzenbergerPerm a ⟨u, hu_mem⟩), ⟨⟨u, hu_mem⟩, rfl⟩⟩
  have hxy : g.val.unop x = y := Subtype.ext (by
    change ((schutzenbergerPerm a ⟨u, hu_mem⟩ x : greenHClass a) : S) = y.val
    rw [coe_schutzenbergerPerm_apply]
    exact WithOne.coe_inj.mp ((coe_mulWithOneRight x.val u).trans hu))
  exact ⟨g, hxy, fun g' hg' ↦ schutzenbergerGroup_apply_injective x (hg'.trans hxy.symm)⟩

/-- Unique element $\sigma_{h, y} \in \Gamma(H_a)$ mapping $h$ to $y$. -/
noncomputable def schutzenbergerElt {a : S} (h y : greenHClass a) : SchutzenbergerGroup a :=
  Classical.choose (existsUnique_schutzenbergerGroup_apply h y).exists

/-- Application property of `Semigroup.schutzenbergerElt`: $\sigma_{h,y}(h) = y$. -/
@[simp, grind =] theorem schutzenbergerElt_apply {a : S} (h y : greenHClass a) :
    (schutzenbergerElt h y).val.unop h = y :=
  Classical.choose_spec (existsUnique_schutzenbergerGroup_apply h y).exists

/-- Uniqueness characterization of `Semigroup.schutzenbergerElt`. -/
theorem schutzenbergerElt_eq_of_apply_eq {a : S} {h y : greenHClass a}
    {g : SchutzenbergerGroup a} (hg : g.val.unop h = y) : g = schutzenbergerElt h y :=
  schutzenbergerGroup_apply_injective h (hg.trans (schutzenbergerElt_apply h y).symm)

/-- At the basepoint $h$, $\sigma_{h, h} = 1$. -/
@[simp] theorem schutzenbergerElt_self {a : S} (h : greenHClass a) :
    schutzenbergerElt h h = 1 :=
  (schutzenbergerElt_eq_of_apply_eq (g := 1) rfl).symm

/-- Injectivity of $y \mapsto \sigma_{h, y}$. -/
theorem schutzenbergerElt_injective {a : S} (h : greenHClass a) :
    Function.Injective (schutzenbergerElt h) := fun x y hxy ↦ by
  have hx := schutzenbergerElt_apply h x
  have hy := schutzenbergerElt_apply h y
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- The Schützenberger multiplication $x \star_h y = x \sigma_{h,y}$ on $H_a$ with basepoint
$h \in H_a$. -/
noncomputable def schutzenbergerMul {a : S} (h x y : greenHClass a) : greenHClass a :=
  (schutzenbergerElt h y).val.unop x

/-- Definitional unfolding of `Semigroup.schutzenbergerMul`. -/
lemma schutzenbergerMul_def {a : S} (h x y : greenHClass a) :
    schutzenbergerMul h x y = (schutzenbergerElt h y).val.unop x := rfl

/-- $\sigma_{h, x \star_h y} = \sigma_{h, x} \sigma_{h, y}$. -/
@[simp] theorem schutzenbergerElt_schutzenbergerMul {a : S} (h x y : greenHClass a) :
    schutzenbergerElt h (schutzenbergerMul h x y) =
      schutzenbergerElt h x * schutzenbergerElt h y := by
  refine (schutzenbergerElt_eq_of_apply_eq ?_).symm
  change (MulOpposite.unop ((schutzenbergerElt h x).val * (schutzenbergerElt h y).val)) h =
    (schutzenbergerElt h y).val.unop x
  rw [MulOpposite.unop_mul, Equiv.Perm.mul_apply, schutzenbergerElt_apply]

/-- Left identity law for `Semigroup.schutzenbergerMul`. -/
@[simp] theorem schutzenbergerMul_left_id {a : S} (h y : greenHClass a) :
    schutzenbergerMul h h y = y :=
  schutzenbergerElt_apply h y

/-- Right identity law for `Semigroup.schutzenbergerMul`. -/
@[simp] theorem schutzenbergerMul_right_id {a : S} (h x : greenHClass a) :
    schutzenbergerMul h x h = x := by
  rw [schutzenbergerMul_def, schutzenbergerElt_self]; rfl

/-- Group structure $(H_a, \star_h)$ on the $\mathcal{H}$-class $H_a$ with identity $h \in H_a$. -/
@[instance_reducible]
noncomputable def schutzenbergerGroupOnH {a : S} (h : greenHClass a) : Group (greenHClass a) where
  mul := schutzenbergerMul h
  mul_assoc x y z := schutzenbergerElt_injective h (by
    change schutzenbergerElt h (schutzenbergerMul h (schutzenbergerMul h x y) z) =
      schutzenbergerElt h (schutzenbergerMul h x (schutzenbergerMul h y z))
    simp only [schutzenbergerElt_schutzenbergerMul, mul_assoc])
  one := h
  one_mul := schutzenbergerMul_left_id h
  mul_one := schutzenbergerMul_right_id h
  inv x := (schutzenbergerElt h x)⁻¹.val.unop h
  inv_mul_cancel x := schutzenbergerElt_injective h (by
    change schutzenbergerElt h (schutzenbergerMul h ((schutzenbergerElt h x)⁻¹.val.unop h) x) =
      schutzenbergerElt h h
    rw [schutzenbergerElt_schutzenbergerMul,
      (schutzenbergerElt_eq_of_apply_eq (g := (schutzenbergerElt h x)⁻¹) rfl).symm,
      inv_mul_cancel, schutzenbergerElt_self])

/-- Canonical group isomorphism $(H_a, \star_h) \simeq^* \Gamma(H_a)$ for any $h \in H_a$. -/
noncomputable def schutzenbergerGroupOnHEquiv {a : S} (h : greenHClass a) :
    let _ := schutzenbergerGroupOnH h
    greenHClass a ≃* SchutzenbergerGroup a := by
  let _ := schutzenbergerGroupOnH h
  exact
    { toFun := schutzenbergerElt h
      invFun := fun g ↦ g.val.unop h
      left_inv := fun x ↦ schutzenbergerElt_apply h x
      right_inv := fun g ↦ (schutzenbergerElt_eq_of_apply_eq rfl).symm
      map_mul' := fun x y ↦ schutzenbergerElt_schutzenbergerMul h x y }

/-- Forward application of `Semigroup.schutzenbergerGroupOnHEquiv`. -/
theorem schutzenbergerGroupOnHEquiv_apply {a : S} (h x : greenHClass a) :
    let _ := schutzenbergerGroupOnH h
    schutzenbergerGroupOnHEquiv h x = schutzenbergerElt h x := rfl

/-- Inverse application of `Semigroup.schutzenbergerGroupOnHEquiv`. -/
theorem schutzenbergerGroupOnHEquiv_symm_apply {a : S} (h : greenHClass a)
    (g : SchutzenbergerGroup a) :
    let _ := schutzenbergerGroupOnH h
    (schutzenbergerGroupOnHEquiv h).symm g = g.val.unop h := rfl

end SimpleTransitivityAndGroupOnH

/-! ### 4. Maximal Subgroups, Green-Class Invariance, and Direct Products -/
section SpecializationsAndInvariance
variable {S : Type*} [Semigroup S]

/-- For an idempotent $e \in E(S)$, $\Gamma(H_e) \simeq^* H_e$ with its maximal subgroup
structure `IdempotentPoset.MaximalSubgroup e`. -/
noncomputable def schutzenbergerGroupEquivMaximalSubgroup (e : IdempotentPoset S) :
    SchutzenbergerGroup e.val ≃* IdempotentPoset.MaximalSubgroup e :=
  let h : greenHClass e.val := ⟨e.val, mem_greenHClass_self e.val⟩
  let stabOfMem : ∀ x : IdempotentPoset.MaximalSubgroup e,
      (x.val : WithOne S) ∈ schutzenbergerStab e.val := fun x ↦
    mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
      rw [mulWithOneRight_coe, e.isIdempotent.mul_eq_right_of_greenRLE x.mem.greenR.1]
      exact x.mem)
  { toFun := fun g ↦ ⟨(g.val.unop h).val, (g.val.unop h).property⟩
    invFun := fun x ↦ ⟨MulOpposite.op (schutzenbergerPerm e.val ⟨x.val, stabOfMem x⟩),
      ⟨⟨x.val, stabOfMem x⟩, rfl⟩⟩
    left_inv := fun g ↦ schutzenbergerGroup_apply_injective h (Subtype.ext (by
      change ((schutzenbergerPerm e.val ⟨(g.val.unop h).val, _⟩ h : greenHClass e.val) : S) =
        (g.val.unop h).val
      rw [coe_schutzenbergerPerm_apply, mulWithOneRight_coe]
      exact e.isIdempotent.mul_eq_right_of_greenRLE (g.val.unop h).property.greenR.1))
    right_inv := fun x ↦ IdempotentPoset.MaximalSubgroup.ext (by
      change ((schutzenbergerPerm e.val ⟨x.val, stabOfMem x⟩ h : greenHClass e.val) : S) = x.val
      rw [coe_schutzenbergerPerm_apply, mulWithOneRight_coe]
      exact e.isIdempotent.mul_eq_right_of_greenRLE x.mem.greenR.1)
    map_mul' := fun g₁ g₂ ↦ IdempotentPoset.MaximalSubgroup.ext (by
      have hg₂ := g₂.property
      let u₂ : schutzenbergerStab e.val := Classical.choose hg₂
      have hu₂ : MulOpposite.op (schutzenbergerPerm e.val u₂) = g₂.val := Classical.choose_spec hg₂
      have hu2_val : mulWithOneRight e.val u₂.val = (g₂.val.unop h).val := by
        rw [← hu₂, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]
      have h_mul : ((g₁ * g₂).val.unop h).val = mulWithOneRight (g₁.val.unop h).val u₂.val := by
        change ((g₂.val.unop (g₁.val.unop h)) : greenHClass e.val).val = _
        rw [← hu₂, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]
      have hid_r : (g₁.val.unop h).val * e.val = (g₁.val.unop h).val :=
        e.isIdempotent.mul_eq_left_of_greenLLE (g₁.val.unop h).property.greenL.1
      change ((g₁ * g₂).val.unop h).val = (g₁.val.unop h).val * (g₂.val.unop h).val
      rw [h_mul]
      exact WithOne.coe_inj.mp (by
        calc WithOne.coe (mulWithOneRight (g₁.val.unop h).val u₂.val)
            = WithOne.coe ((g₁.val.unop h).val * e.val) * u₂.val := by
              rw [hid_r, coe_mulWithOneRight]
          _ = WithOne.coe (g₁.val.unop h).val * WithOne.coe (mulWithOneRight e.val u₂.val) := by
              rw [WithOne.coe_mul, mul_assoc, coe_mulWithOneRight]
          _ = WithOne.coe ((g₁.val.unop h).val * (g₂.val.unop h).val) := by
              rw [hu2_val, WithOne.coe_mul])) }

/-- Underlying value of `Semigroup.schutzenbergerGroupEquivMaximalSubgroup`. -/
@[simp, grind =] theorem val_schutzenbergerGroupEquivMaximalSubgroup (e : IdempotentPoset S)
    (g : SchutzenbergerGroup e.val) :
    (schutzenbergerGroupEquivMaximalSubgroup e g).val =
      (g.val.unop ⟨e.val, mem_greenHClass_self e.val⟩).val := rfl

/-- Inverse application of `Semigroup.schutzenbergerGroupEquivMaximalSubgroup` on `z`. -/
@[simp, grind =] theorem schutzenbergerGroupEquivMaximalSubgroup_symm_unop_coe
    (e : IdempotentPoset S) (x : IdempotentPoset.MaximalSubgroup e) (z : greenHClass e.val) :
    (((schutzenbergerGroupEquivMaximalSubgroup e).symm x).val.unop z : S) = z.val * x.val := rfl

/-- Transport of `Semigroup.SchutzenbergerGroup` across a bijection of $\mathcal{H}$-classes
compatible with membership. -/
noncomputable def schutzenbergerGroupEquivOfPermEquiv {a b : S}
    (e : greenHClass a ≃ greenHClass b)
    (hmap : ∀ g : SchutzenbergerGroup a,
      MulOpposite.op (e.permCongr g.val.unop) ∈ SchutzenbergerGroup b)
    (hinv : ∀ g : SchutzenbergerGroup b,
      MulOpposite.op (e.symm.permCongr g.val.unop) ∈ SchutzenbergerGroup a) :
    SchutzenbergerGroup a ≃* SchutzenbergerGroup b where
  toFun g := ⟨MulOpposite.op (e.permCongr g.val.unop), hmap g⟩
  invFun g := ⟨MulOpposite.op (e.symm.permCongr g.val.unop), hinv g⟩
  left_inv g := Subtype.ext (by
    change MulOpposite.op (e.symm.permCongr (e.permCongr g.val.unop)) = g.val
    rw [← Equiv.permCongr_symm, Equiv.symm_apply_apply, MulOpposite.op_unop])
  right_inv g := Subtype.ext (by
    change MulOpposite.op (e.permCongr (e.symm.permCongr g.val.unop)) = g.val
    rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply, MulOpposite.op_unop])
  map_mul' g₁ g₂ := Subtype.ext (by
    change MulOpposite.op (e.permCongr (g₂.val.unop * g₁.val.unop)) =
      MulOpposite.op (e.permCongr g₁.val.unop) * MulOpposite.op (e.permCongr g₂.val.unop)
    rw [← MulOpposite.op_mul, Equiv.permCongr_mul])

/-- $\mathcal{H}$-related elements have isomorphic Schützenberger groups:
$a \mathrel{\mathcal{H}} b \implies \Gamma(H_a) \simeq^* \Gamma(H_b)$. -/
noncomputable def schutzenbergerGroupEquivOfGreenH {a b : S} (h : GreenH a b) :
    SchutzenbergerGroup a ≃* SchutzenbergerGroup b :=
  let hEq : greenHClass a = greenHClass b := greenHClass_eq_of_greenH h
  let e : greenHClass a ≃ greenHClass b :=
    { toFun := fun x ↦ ⟨x.val, hEq.subset x.property⟩
      invFun := fun y ↦ ⟨y.val, hEq.symm.subset y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hStab : ∀ {x y : S}, greenHClass x = greenHClass y →
      schutzenbergerStab x = schutzenbergerStab y := fun hxy ↦ by
    ext u; simp only [mem_schutzenbergerStab_iff, hxy]
  schutzenbergerGroupEquivOfPermEquiv e
    (fun g ↦ by
      obtain ⟨u, hu⟩ := g.property
      refine ⟨⟨u.val, (hStab hEq).subset u.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun y ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight y.val u.val = ((g.val.unop (e.symm y) : greenHClass a) : S)
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]; rfl)
    (fun g ↦ by
      obtain ⟨u, hu⟩ := g.property
      refine ⟨⟨u.val, (hStab hEq.symm).subset u.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun x ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight x.val u.val = ((g.val.unop (e x) : greenHClass b) : S)
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]; rfl)

/-- Action of `Semigroup.schutzenbergerGroupEquivOfGreenH` on elements of $H_b$. -/
@[simp, grind =] theorem schutzenbergerGroupEquivOfGreenH_apply_unop_coe {a b : S}
    (h : GreenH a b) (g : SchutzenbergerGroup a) (y : greenHClass b) :
    ((schutzenbergerGroupEquivOfGreenH h g).val.unop y : S) =
      (g.val.unop ⟨y.val, (greenHClass_eq_of_greenH h).symm.subset y.property⟩).val := rfl

/-- Explicit isomorphism $\Gamma(H_a) \simeq^* \Gamma(H_b)$ induced by left translation
$p a = b$, $q b = a$. -/
noncomputable def schutzenbergerGroupEquivOfLeftMul {a b : S} {p q : WithOne S}
    (hp : p * WithOne.coe a = WithOne.coe b) (hq : q * WithOne.coe b = WithOne.coe a) :
    SchutzenbergerGroup a ≃* SchutzenbergerGroup b :=
  let e := greenHClassEquivOfLeftMul hp hq
  have hStab_fwd : ∀ u ∈ schutzenbergerStab a, u ∈ schutzenbergerStab b := fun u hu ↦
    mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
      have hba : mulWithOneLeft p a = b := WithOne.coe_inj.mp ((coe_mulWithOneLeft p a).trans hp)
      have ha_mem := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp hu
      have hmem : mulWithOneLeft p (mulWithOneRight a u) ∈ greenHClass b :=
        (e ⟨mulWithOneRight a u, ha_mem⟩).property
      rwa [← mulWithOneLeft_mulWithOneRight, hba] at hmem)
  have hStab_bwd : ∀ u ∈ schutzenbergerStab b, u ∈ schutzenbergerStab a := fun u hu ↦
    mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
      have hab : mulWithOneLeft q b = a := WithOne.coe_inj.mp ((coe_mulWithOneLeft q b).trans hq)
      have hb_mem := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp hu
      have hmem : mulWithOneLeft q (mulWithOneRight b u) ∈ greenHClass a :=
        (e.symm ⟨mulWithOneRight b u, hb_mem⟩).property
      rwa [← mulWithOneLeft_mulWithOneRight, hab] at hmem)
  schutzenbergerGroupEquivOfPermEquiv e
    (fun g ↦ by
      obtain ⟨u, hu⟩ := g.property
      refine ⟨⟨u.val, hStab_fwd u.val u.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun y ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight y.val u.val = mulWithOneLeft p (g.val.unop (e.symm y)).val
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply, ← mulWithOneLeft_mulWithOneRight]
      exact congrArg (mulWithOneRight · u.val) (congrArg Subtype.val (e.apply_symm_apply y).symm))
    (fun g ↦ by
      obtain ⟨u, hu⟩ := g.property
      refine ⟨⟨u.val, hStab_bwd u.val u.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun x ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight x.val u.val = mulWithOneLeft q (g.val.unop (e x)).val
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply, ← mulWithOneLeft_mulWithOneRight]
      exact congrArg (mulWithOneRight · u.val) (congrArg Subtype.val (e.symm_apply_apply x).symm))

/-- $\mathcal{L}$-related elements have isomorphic Schützenberger groups. -/
theorem exists_mulEquiv_schutzenbergerGroup_of_greenL {a b : S} (h : GreenL a b) :
    Nonempty (SchutzenbergerGroup a ≃* SchutzenbergerGroup b) :=
  let ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := h
  ⟨schutzenbergerGroupEquivOfLeftMul hq hp⟩

/-- Explicit isomorphism $\Gamma(H_a) \simeq^* \Gamma(H_b)$ induced by right translation
$a u = b$, $b v = a$. -/
noncomputable def schutzenbergerGroupEquivOfRightMul {a b : S} {u v : WithOne S}
    (hu : WithOne.coe a * u = WithOne.coe b) (hv : WithOne.coe b * v = WithOne.coe a) :
    SchutzenbergerGroup a ≃* SchutzenbergerGroup b :=
  let e := greenHClassEquivOfRightMul hu hv
  have hStab_fwd : ∀ w ∈ schutzenbergerStab a, v * w * u ∈ schutzenbergerStab b := fun w hw ↦
    mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
      have hba : mulWithOneRight b v = a := WithOne.coe_inj.mp ((coe_mulWithOneRight b v).trans hv)
      have ha_mem := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp hw
      rw [← mulWithOneRight_mul, ← mulWithOneRight_mul, hba]
      exact (e ⟨mulWithOneRight a w, ha_mem⟩).property)
  have hStab_bwd : ∀ w ∈ schutzenbergerStab b, u * w * v ∈ schutzenbergerStab a := fun w hw ↦
    mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
      have hab : mulWithOneRight a u = b := WithOne.coe_inj.mp ((coe_mulWithOneRight a u).trans hu)
      have hb_mem := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp hw
      rw [← mulWithOneRight_mul, ← mulWithOneRight_mul, hab]
      exact (e.symm ⟨mulWithOneRight b w, hb_mem⟩).property)
  schutzenbergerGroupEquivOfPermEquiv e
    (fun g ↦ by
      obtain ⟨w, hw⟩ := g.property
      refine ⟨⟨v * w.val * u, hStab_fwd w.val w.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun y ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight y.val (v * w.val * u) = mulWithOneRight (g.val.unop (e.symm y)).val u
      rw [← hw, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]
      change mulWithOneRight y.val (v * w.val * u) =
        mulWithOneRight (mulWithOneRight (mulWithOneRight y.val v) w.val) u
      rw [mulWithOneRight_mul, mulWithOneRight_mul, mul_assoc])
    (fun g ↦ by
      obtain ⟨w, hw⟩ := g.property
      refine ⟨⟨u * w.val * v, hStab_bwd w.val w.property⟩,
        congrArg MulOpposite.op (Equiv.ext fun x ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight x.val (u * w.val * v) = mulWithOneRight (g.val.unop (e x)).val v
      rw [← hw, MulOpposite.unop_op, coe_schutzenbergerPerm_apply]
      change mulWithOneRight x.val (u * w.val * v) =
        mulWithOneRight (mulWithOneRight (mulWithOneRight x.val u) w.val) v
      rw [mulWithOneRight_mul, mulWithOneRight_mul, mul_assoc])

/-- $\mathcal{R}$-related elements have isomorphic Schützenberger groups. -/
theorem exists_mulEquiv_schutzenbergerGroup_of_greenR {a b : S} (h : GreenR a b) :
    Nonempty (SchutzenbergerGroup a ≃* SchutzenbergerGroup b) :=
  let ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ := h
  ⟨schutzenbergerGroupEquivOfRightMul hv hu⟩

/-- **Green's $\mathcal{D}$-class invariance theorem**: all $\mathcal{H}$-classes inside a common
$\mathcal{D}$-class have isomorphic Schützenberger groups. -/
theorem exists_mulEquiv_schutzenbergerGroup_of_greenD {a b : S} (h : GreenD a b) :
    Nonempty (SchutzenbergerGroup a ≃* SchutzenbergerGroup b) := by
  obtain ⟨c, hac, hcb⟩ := h
  obtain ⟨e₁⟩ := exists_mulEquiv_schutzenbergerGroup_of_greenL hac
  obtain ⟨e₂⟩ := exists_mulEquiv_schutzenbergerGroup_of_greenR hcb
  exact ⟨e₁.trans e₂⟩

private lemma exists_mul_of_greenL {U : Type*} [Semigroup U] {c z : U}
    (hc : ∃ u : U, u * c = c) (hzc : GreenL z c) :
    (∃ u : U, u * c = z) ∧ (∃ v : U, v * z = c) := by
  obtain ⟨u₀, hu₀⟩ := hc
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hzc
  refine ⟨WithOne.cases_on u (fun h1 ↦ ⟨u₀, by
      have := WithOne.coe_inj.mp ((one_mul _).symm.trans h1); exact this ▸ hu₀⟩)
      (fun s hs ↦ ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s c).trans hs)⟩) hu,
    WithOne.cases_on v (fun h1 ↦ ⟨u₀, by
      have := WithOne.coe_inj.mp ((one_mul _).symm.trans h1); exact this.symm ▸ hu₀⟩)
      (fun s hs ↦ ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s z).trans hs)⟩) hv⟩

private lemma exists_mul_of_greenR {U : Type*} [Semigroup U] {c z : U}
    (hc : ∃ u : U, c * u = c) (hzc : GreenR z c) :
    (∃ u : U, c * u = z) ∧ (∃ v : U, z * v = c) := by
  obtain ⟨u₀, hu₀⟩ := hc
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hzc
  refine ⟨WithOne.cases_on u (fun h1 ↦ ⟨u₀, by
      have := WithOne.coe_inj.mp ((mul_one _).symm.trans h1); exact this ▸ hu₀⟩)
      (fun s hs ↦ ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul c s).trans hs)⟩) hu,
    WithOne.cases_on v (fun h1 ↦ ⟨u₀, by
      have := WithOne.coe_inj.mp ((mul_one _).symm.trans h1); exact this.symm ▸ hu₀⟩)
      (fun s hs ↦ ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul z s).trans hs)⟩) hv⟩

section DirectProduct
variable {T : Type*} [Semigroup T]

/-- Characterization of the $\mathcal{H}$-class of $(a, b)$ in $S \times T$ for self-absorbing
elements $a \in S$ and $b \in T$. -/
theorem mem_greenHClass_prod_iff {a : S} {b : T}
    (haL : ∃ s : S, s * a = a) (haR : ∃ s : S, a * s = a)
    (hbL : ∃ t : T, t * b = b) (hbR : ∃ t : T, b * t = b)
    {x : S} {y : T} :
    (x, y) ∈ greenHClass (a, b) ↔ x ∈ greenHClass a ∧ y ∈ greenHClass b := by
  refine ⟨fun h ↦ ⟨h.map (MulHom.fst S T), h.map (MulHom.snd S T)⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := exists_mul_of_greenL haL hx.greenL
  obtain ⟨⟨s₃, hs₃⟩, ⟨s₄, hs₄⟩⟩ := exists_mul_of_greenR haR hx.greenR
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := exists_mul_of_greenL hbL hy.greenL
  obtain ⟨⟨t₃, ht₃⟩, ⟨t₄, ht₄⟩⟩ := exists_mul_of_greenR hbR hy.greenR
  exact ⟨⟨⟨((s₁, t₁) : S × T),
        by rw [← WithOne.coe_mul]; exact congrArg WithOne.coe (Prod.ext hs₁ ht₁)⟩,
      ⟨((s₂, t₂) : S × T),
        by rw [← WithOne.coe_mul]; exact congrArg WithOne.coe (Prod.ext hs₂ ht₂)⟩⟩,
    ⟨⟨((s₃, t₃) : S × T),
        by rw [← WithOne.coe_mul]; exact congrArg WithOne.coe (Prod.ext hs₃ ht₃)⟩,
      ⟨((s₄, t₄) : S × T),
        by rw [← WithOne.coe_mul]; exact congrArg WithOne.coe (Prod.ext hs₄ ht₄)⟩⟩⟩

/-- Direct product isomorphism $\Gamma(H_{(a, b)}) \simeq^* \Gamma(H_a) \times \Gamma(H_b)$ for
self-absorbing semigroup elements $a \in S$ and $b \in T$. -/
noncomputable def schutzenbergerGroupProdEquivOfMul {a : S} {b : T}
    (haL : ∃ s : S, s * a = a) (haR : ∃ s : S, a * s = a)
    (hbL : ∃ t : T, t * b = b) (hbR : ∃ t : T, b * t = b) :
    SchutzenbergerGroup (a, b) ≃* SchutzenbergerGroup a × SchutzenbergerGroup b :=
  let ha : greenHClass a := ⟨a, mem_greenHClass_self a⟩
  let hb : greenHClass b := ⟨b, mem_greenHClass_self b⟩
  let hab : greenHClass (a, b) := ⟨(a, b), mem_greenHClass_self (a, b)⟩
  have hmem : ∀ z : greenHClass (a, b), z.val.1 ∈ greenHClass a ∧ z.val.2 ∈ greenHClass b := fun z ↦
    (mem_greenHClass_prod_iff haL haR hbL hbR).mp z.property
  let proj (g : SchutzenbergerGroup (a, b)) :
      SchutzenbergerGroup a × SchutzenbergerGroup b :=
    (schutzenbergerElt ha ⟨(g.val.unop hab).val.1, (hmem (g.val.unop hab)).1⟩,
      schutzenbergerElt hb ⟨(g.val.unop hab).val.2, (hmem (g.val.unop hab)).2⟩)
  have hproj_act : ∀ (g : SchutzenbergerGroup (a, b)) (z : greenHClass (a, b)),
      (g.val.unop z).val = (((proj g).1.val.unop ⟨z.val.1, (hmem z).1⟩).val,
        ((proj g).2.val.unop ⟨z.val.2, (hmem z).2⟩).val) := by
    intro g z
    obtain ⟨w, hw_op⟩ := g.property
    have hgw : g = ⟨MulOpposite.op (schutzenbergerPerm (a, b) w), ⟨w, rfl⟩⟩ :=
      Subtype.ext hw_op.symm
    subst hgw
    have hcase : w.val = 1 ∨ ∃ st : S × T, w.val = ↑st :=
      WithOne.cases_on w.val (Or.inl rfl) (fun st ↦ Or.inr ⟨st, rfl⟩)
    rcases hcase with hw | ⟨⟨s, t⟩, hw⟩
    · have h1 : (⟨MulOpposite.op (schutzenbergerPerm (a, b) w), ⟨w, rfl⟩⟩ :
          SchutzenbergerGroup (a, b)) = 1 :=
        Subtype.ext (congrArg MulOpposite.op (Equiv.ext fun u ↦ Subtype.ext (by
          rw [coe_schutzenbergerPerm_apply, hw, mulWithOneRight_one]; rfl)))
      rw [h1]
      have hpa : (proj 1).1 = 1 := schutzenbergerElt_self ha
      have hpb : (proj 1).2 = 1 := schutzenbergerElt_self hb
      rw [hpa, hpb]; rfl
    · have hst : (a * s, b * t) ∈ greenHClass (a, b) := by
        have hm := mem_schutzenbergerStab_iff_mulWithOneRight_mem.mp w.property
        rwa [hw, mulWithOneRight_coe] at hm
      have hs_mem : (s : WithOne S) ∈ schutzenbergerStab a :=
        mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (hst.map (MulHom.fst S T))
      have ht_mem : (t : WithOne T) ∈ schutzenbergerStab b :=
        mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (hst.map (MulHom.snd S T))
      have hpa : (proj ⟨MulOpposite.op (schutzenbergerPerm (a, b) w), ⟨w, rfl⟩⟩).1 =
          ⟨MulOpposite.op (schutzenbergerPerm a ⟨s, hs_mem⟩), ⟨⟨s, hs_mem⟩, rfl⟩⟩ :=
        (schutzenbergerElt_eq_of_apply_eq (Subtype.ext (by
          change ((schutzenbergerPerm a ⟨s, hs_mem⟩ ha : greenHClass a) : S) =
            ((schutzenbergerPerm (a, b) w hab : greenHClass (a, b)) : S × T).1
          rw [coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply, hw]; rfl))).symm
      have hpb : (proj ⟨MulOpposite.op (schutzenbergerPerm (a, b) w), ⟨w, rfl⟩⟩).2 =
          ⟨MulOpposite.op (schutzenbergerPerm b ⟨t, ht_mem⟩), ⟨⟨t, ht_mem⟩, rfl⟩⟩ :=
        (schutzenbergerElt_eq_of_apply_eq (Subtype.ext (by
          change ((schutzenbergerPerm b ⟨t, ht_mem⟩ hb : greenHClass b) : T) =
            ((schutzenbergerPerm (a, b) w hab : greenHClass (a, b)) : S × T).2
          rw [coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply, hw]; rfl))).symm
      rw [hpa, hpb]
      change ((schutzenbergerPerm (a, b) w z : greenHClass (a, b)) : S × T) =
        (((schutzenbergerPerm a ⟨s, hs_mem⟩ ⟨z.val.1, (hmem z).1⟩ : greenHClass a) : S),
          ((schutzenbergerPerm b ⟨t, ht_mem⟩ ⟨z.val.2, (hmem z).2⟩ : greenHClass b) : T))
      rw [coe_schutzenbergerPerm_apply, coe_schutzenbergerPerm_apply,
        coe_schutzenbergerPerm_apply, hw]; rfl
  { toFun := proj
    invFun := fun p ↦ schutzenbergerElt hab ⟨((p.1.val.unop ha).val, (p.2.val.unop hb).val),
      (mem_greenHClass_prod_iff haL haR hbL hbR).mpr ⟨(p.1.val.unop ha).property,
          (p.2.val.unop hb).property⟩⟩
    left_inv := fun g ↦ schutzenbergerGroup_apply_injective hab (by
      dsimp only
      rw [schutzenbergerElt_apply]
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (schutzenbergerElt_apply ha _))
        (congrArg Subtype.val (schutzenbergerElt_apply hb _))))
    right_inv := fun p ↦ Prod.ext
      (schutzenbergerGroup_apply_injective ha (Subtype.ext (by
        dsimp only [proj]
        have heq := congrArg (Prod.fst ∘ Subtype.val) (schutzenbergerElt_apply hab
          ⟨((p.1.val.unop ha).val, (p.2.val.unop hb).val),
            (mem_greenHClass_prod_iff haL haR hbL hbR).mpr
              ⟨(p.1.val.unop ha).property, (p.2.val.unop hb).property⟩⟩)
        change ((schutzenbergerElt ha _).val.unop ha).val = (p.1.val.unop ha).val
        rw [schutzenbergerElt_apply]; exact heq)))
      (schutzenbergerGroup_apply_injective hb (Subtype.ext (by
        dsimp only [proj]
        have heq := congrArg (Prod.snd ∘ Subtype.val) (schutzenbergerElt_apply hab
          ⟨((p.1.val.unop ha).val, (p.2.val.unop hb).val),
            (mem_greenHClass_prod_iff haL haR hbL hbR).mpr
              ⟨(p.1.val.unop ha).property, (p.2.val.unop hb).property⟩⟩)
        change ((schutzenbergerElt hb _).val.unop hb).val = (p.2.val.unop hb).val
        rw [schutzenbergerElt_apply]; exact heq)))
    map_mul' := fun g₁ g₂ ↦ Prod.ext
      (schutzenbergerElt_eq_of_apply_eq (Subtype.ext (by
        dsimp only [proj]
        change ((proj g₂).1.val.unop ((proj g₁).1.val.unop ha)).val = ((g₁ * g₂).val.unop hab).val.1
        have h1 : (proj g₁).1.val.unop ha = ⟨(g₁.val.unop hab).val.1, (hmem (g₁.val.unop hab)).1⟩ :=
          schutzenbergerElt_apply ha _
        have hmul : (g₁ * g₂).val.unop hab = g₂.val.unop (g₁.val.unop hab) := rfl
        rw [h1, hmul]
        exact (congrArg Prod.fst (hproj_act g₂ (g₁.val.unop hab))).symm))).symm
      (schutzenbergerElt_eq_of_apply_eq (Subtype.ext (by
        dsimp only [proj]
        change ((proj g₂).2.val.unop ((proj g₁).2.val.unop hb)).val = ((g₁ * g₂).val.unop hab).val.2
        have h1 : (proj g₁).2.val.unop hb = ⟨(g₁.val.unop hab).val.2, (hmem (g₁.val.unop hab)).2⟩ :=
          schutzenbergerElt_apply hb _
        have hmul : (g₁ * g₂).val.unop hab = g₂.val.unop (g₁.val.unop hab) := rfl
        rw [h1, hmul]
        exact (congrArg Prod.snd (hproj_act g₂ (g₁.val.unop hab))).symm))).symm }

/-- Direct product isomorphism $\Gamma(H_{(a, b)}) \simeq^* \Gamma(H_a) \times \Gamma(H_b)$ on
monoids $M$ and $N$. -/
noncomputable def schutzenbergerGroupProdEquiv {M N : Type*} [Monoid M] [Monoid N]
    (a : M) (b : N) :
    SchutzenbergerGroup (a, b) ≃* SchutzenbergerGroup a × SchutzenbergerGroup b :=
  schutzenbergerGroupProdEquivOfMul ⟨1, one_mul a⟩ ⟨1, mul_one a⟩ ⟨1, one_mul b⟩ ⟨1, mul_one b⟩

/-- Direct product isomorphism $\Gamma(H_{(a, b)}) \simeq^* \Gamma(H_a) \times \Gamma(H_b)$ for
von Neumann regular elements $a \in S$ and $b \in T$. -/
noncomputable def schutzenbergerGroupProdEquivOfRegular {a : S} {b : T}
    (ha : IsVonNeumannRegularElem a) (hb : IsVonNeumannRegularElem b) :
    SchutzenbergerGroup (a, b) ≃* SchutzenbergerGroup a × SchutzenbergerGroup b :=
  let x := Classical.choose ha
  let hx : a * x * a = a := Classical.choose_spec ha
  let y := Classical.choose hb
  let hy : b * y * b = b := Classical.choose_spec hb
  schutzenbergerGroupProdEquivOfMul ⟨a * x, hx⟩ ⟨x * a, by rw [← mul_assoc, hx]⟩
    ⟨b * y, hy⟩ ⟨y * b, by rw [← mul_assoc, hy]⟩

end DirectProduct
end SpecializationsAndInvariance

/-! ### 5. Nontrivial Witnesses and Sharpness Counterexample -/
section Witnesses
open Multiplicative

/-- Counterexample showing that the direct-product isomorphism can fail for arbitrary semigroups
without identity or self-absorption: on `Multiplicative ℕ+ × Multiplicative (ZMod 2)` at
`(ofAdd 1, 1)`, the left factor has a non-self-absorbing singleton $\mathcal{H}$-class, making
$\Gamma(H_{(1, 1)})$ trivial while
$\Gamma(H_1) \times \Gamma(H_1) \simeq \mathbb{Z}/2\mathbb{Z}$. -/
theorem isEmpty_schutzenbergerGroupProdEquiv_pnat_zmod2 :
    IsEmpty (SchutzenbergerGroup (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2))) ≃*
      SchutzenbergerGroup (ofAdd (1 : ℕ+)) ×
        SchutzenbergerGroup (1 : Multiplicative (ZMod 2))) :=
  ⟨fun φ ↦ by
    have hSubH :
        Subsingleton (greenHClass (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2)))) :=
      ⟨fun ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, hx'y'⟩ ↦ by
        have h_eq : ∀ {u : Multiplicative ℕ+} {v : Multiplicative (ZMod 2)},
            (u, v) ∈ greenHClass (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2))) →
            (u, v) = (ofAdd 1, 1) := by
          intro u v huv
          obtain ⟨w₁, hw₁⟩ := huv.greenL.1
          obtain ⟨w₂, hw₂⟩ := huv.greenL.2
          have hmul : (w₂ * w₁) * WithOne.coe (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2))) =
              WithOne.coe (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2))) := by
            rw [mul_assoc, hw₁, hw₂]
          have hc1 : w₁ = 1 ∨ ∃ p : Multiplicative ℕ+ × Multiplicative (ZMod 2), w₁ = ↑p :=
            WithOne.cases_on w₁ (Or.inl rfl) (fun p ↦ Or.inr ⟨p, rfl⟩)
          rcases hc1 with h1 | ⟨p, hp⟩
          · rw [h1, one_mul] at hw₁
            exact (WithOne.coe_inj.mp hw₁).symm
          · exfalso
            have hc2 : w₂ = 1 ∨ ∃ q : Multiplicative ℕ+ × Multiplicative (ZMod 2), w₂ = ↑q :=
              WithOne.cases_on w₂ (Or.inl rfl) (fun q ↦ Or.inr ⟨q, rfl⟩)
            rcases hc2 with h2 | ⟨q, hq⟩
            · rw [h2, one_mul, hp, ← WithOne.coe_mul] at hmul
              have hfst : p.1 * ofAdd 1 = ofAdd 1 := congrArg Prod.fst (WithOne.coe_inj.mp hmul)
              have hadd : (p.1.toAdd : ℕ) + 1 = 1 := congrArg (PNat.val ∘ toAdd) hfst
              have hpos : 0 < (p.1.toAdd : ℕ) := p.1.toAdd.pos
              omega
            · rw [hp, hq, ← WithOne.coe_mul, ← WithOne.coe_mul] at hmul
              have hfst : q.1 * p.1 * ofAdd 1 = ofAdd 1 :=
                congrArg Prod.fst (WithOne.coe_inj.mp hmul)
              have hadd : ((q.1.toAdd : ℕ) + (p.1.toAdd : ℕ)) + 1 = 1 :=
                congrArg (PNat.val ∘ toAdd) hfst
              have hpos : 0 < (p.1.toAdd : ℕ) := p.1.toAdd.pos
              omega
        exact Subtype.ext ((h_eq hxy).trans (h_eq hx'y').symm)⟩
    have hSubG :
        Subsingleton (SchutzenbergerGroup (ofAdd (1 : ℕ+), (1 : Multiplicative (ZMod 2)))) :=
      ⟨fun g₁ g₂ ↦ schutzenbergerGroup_apply_injective
        ⟨(ofAdd 1, 1), mem_greenHClass_self _⟩ (Subsingleton.elim _ _)⟩
    let e₁ : IdempotentPoset (Multiplicative (ZMod 2)) := ⟨1, IsIdempotentElem.one⟩
    let ψ : SchutzenbergerGroup (1 : Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2) :=
      (schutzenbergerGroupEquivMaximalSubgroup e₁).trans
        { toFun := fun x ↦ x.val
          invFun := fun x ↦ ⟨x, Group.greenH x 1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
    have hne : (1 : Multiplicative (ZMod 2)) ≠ ofAdd 1 := fun h ↦ by
      have h0 : (0 : ZMod 2) = 1 := congrArg toAdd h
      exact zero_ne_one h0
    have hneq : φ.symm (1, ψ.symm 1) ≠ φ.symm (1, ψ.symm (ofAdd 1)) :=
      φ.symm.injective.ne (fun h ↦ hne (ψ.symm.injective (congrArg Prod.snd h)))
    exact hneq (Subsingleton.elim _ _)⟩

/-- On `Multiplicative ℕ`, the non-idempotent $\mathcal{H}$-class of `ofAdd 1` has trivial
Schützenberger group. -/
theorem subsingleton_schutzenbergerGroup_multiplicative_nat_one :
    Subsingleton (SchutzenbergerGroup (ofAdd (1 : ℕ))) ∧
      ¬ IsIdempotentElem (ofAdd (1 : ℕ)) := by
  refine ⟨⟨fun g₁ g₂ ↦ schutzenbergerGroup_apply_injective
      ⟨ofAdd 1, mem_greenHClass_self _⟩ (Subtype.ext ?_)⟩, fun h ↦ ?_⟩
  · exact (isCombinatorial_multiplicative_nat
      (g₁.val.unop ⟨ofAdd 1, mem_greenHClass_self _⟩).property).trans
      (isCombinatorial_multiplicative_nat
          (g₂.val.unop ⟨ofAdd 1, mem_greenHClass_self _⟩).property).symm
  · have h2 : (1 : ℕ) + 1 = 1 := congrArg toAdd h.eq
    omega

/-- `[Nontrivial]` witness of a non-idempotent $\mathcal{H}$-class with nontrivial Schützenberger
group: on `Multiplicative ℕ × Equiv.Perm (Fin 3)` at `(ofAdd 1, 1)`, $H_{(1, 1)}$ contains no
idempotent yet $\Gamma(H_{(1, 1)})$ is nontrivial. -/
theorem exists_nonIdempotent_nontrivial_schutzenbergerGroup :
    (∀ e ∈ greenHClass (ofAdd (1 : ℕ), (1 : Equiv.Perm (Fin 3))), ¬ IsIdempotentElem e) ∧
      Nontrivial (SchutzenbergerGroup (ofAdd (1 : ℕ), (1 : Equiv.Perm (Fin 3)))) := by
  refine ⟨fun e he he_idem ↦ ?_, ?_⟩
  · have h1 : e.1 ∈ greenHClass (ofAdd (1 : ℕ)) :=
      he.map (MulHom.fst (Multiplicative ℕ) (Equiv.Perm (Fin 3)))
    have he1 : e.1 = ofAdd 1 := isCombinatorial_multiplicative_nat h1
    have h2 : toAdd e.1 + toAdd e.1 = toAdd e.1 := congrArg (toAdd ∘ Prod.fst) he_idem.eq
    rw [he1, toAdd_ofAdd] at h2
    omega
  · let e₁ : IdempotentPoset (Equiv.Perm (Fin 3)) := ⟨1, IsIdempotentElem.one⟩
    let ψ : SchutzenbergerGroup (1 : Equiv.Perm (Fin 3)) ≃* Equiv.Perm (Fin 3) :=
      (schutzenbergerGroupEquivMaximalSubgroup e₁).trans
        { toFun := fun x ↦ x.val
          invFun := fun x ↦ ⟨x, Group.greenH x 1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
    let φ := schutzenbergerGroupProdEquiv (ofAdd (1 : ℕ)) (1 : Equiv.Perm (Fin 3))
    have hswap : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by
      intro h
      have h0 : Equiv.swap (0 : Fin 3) 1 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (· 0) h
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h0
      exact Fin.zero_ne_one h0.symm
    exact ⟨⟨φ.symm (1, ψ.symm 1), φ.symm (1, ψ.symm (Equiv.swap 0 1)),
      fun h ↦ hswap (ψ.symm.injective (Prod.ext_iff.mp (φ.symm.injective h)).2).symm⟩⟩

end Witnesses
end Semigroup
