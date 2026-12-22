module

public import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Basic

/-!
# Polycyclic Monoid Structure: Congruence-Freeness, Green's Classes, and Rank Invariance

Structural theory for polycyclic monoids extending
`PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Basic`: congruence-freeness of
$\mathcal{P}_\alpha$ ($|\alpha| \ge 2$) and the universal isomorphism $\mathcal{P}_\Lambda \simeq^*
S$; the positive submonoid $S^+ \simeq^* \Lambda^*$, unique normal forms, Green's $\mathcal{R}$-
and $\mathcal{L}$-classes, combinatoriality ($\mathcal{H} = \Delta$), and $0$-bisimplicity both for
abstract polycyclic monoids $S$ and for $\mathcal{P}_\alpha$ over arbitrary alphabets $\alpha$; and
intrinsic recovery of $\Lambda = \mathrm{Irr}(\mathcal{R}_1)$, unrestricted rank invariance, and
finite two-sided multiplication fibers.

## Main definitions

- `PaperLib.Semigroup.PolycyclicMonoid.congr`: functorial isomorphism
  $\mathcal{P}_\alpha \simeq^* \mathcal{P}_\beta$ induced by $\alpha \simeq \beta$.
- `PaperLib.Semigroup.polycyclicEvalMulEquiv`: universal isomorphism $\mathcal{P}_\Lambda \simeq^*
  S$ for any polycyclic generating set $\Lambda \subseteq S$.
- `PaperLib.Semigroup.posSubmonoid`, `PaperLib.Semigroup.posSubmonoidMulEquiv`: positive submonoid
  $S^+ = \langle \Lambda \rangle$ and canonical isomorphism $\Lambda^* \simeq^* S^+$.

## Main results

- `PaperLib.Semigroup.PolycyclicMonoid.con_eq_bot_or_top`,
  `PaperLib.Semigroup.polycyclicEvalMulEquiv_unique`,
  `PaperLib.Semigroup.IsPolycyclicMonoid.con_eq_bot_or_top`.
- `PaperLib.Semigroup.mul_star_self_of_mem_posSubmonoid`,
  `PaperLib.Semigroup.ne_zero_of_mem_posSubmonoid`,
  `PaperLib.Semigroup.star_mul_eq_star_mul_iff_of_mem_posSubmonoid`,
  `PaperLib.Semigroup.existsUnique_posSubmonoid_normalForm`,
  `PaperLib.Semigroup.greenRClass_one_eq_posSubmonoid`,
  `PaperLib.Semigroup.rightUnitSubmonoid_eq_posSubmonoid`,
  `PaperLib.Semigroup.greenRClass_star_pos`, `PaperLib.Semigroup.greenRClass_star_mul_pos`,
  `PaperLib.Semigroup.greenRClass_star_mul_self`, `PaperLib.Semigroup.greenRClass_star_pos_inj`,
  `PaperLib.Semigroup.exists_mem_posSubmonoid_greenRClass_eq`,
  `PaperLib.Semigroup.existsUnique_mem_posSubmonoid_greenRClass_eq`,
  `PaperLib.Semigroup.mem_image_star_posSubmonoid_iff_star_mul_eq_one`,
  `PaperLib.Semigroup.mem_image_star_posSubmonoid_iff_greenL_one`,
  `PaperLib.Semigroup.greenLClass_one_eq_image_star_posSubmonoid`,
  `PaperLib.Semigroup.greenLClass_pos`, `PaperLib.Semigroup.greenLClass_star_mul_pos`,
  `PaperLib.Semigroup.greenLClass_star_mul_self_right`, `PaperLib.Semigroup.greenLClass_pos_inj`,
  `PaperLib.Semigroup.exists_mem_posSubmonoid_greenLClass_eq`,
  `PaperLib.Semigroup.existsUnique_mem_posSubmonoid_greenLClass_eq`,
  `PaperLib.Semigroup.IsPolycyclicMonoid.isCombinatorial`,
  `PaperLib.Semigroup.IsPolycyclicMonoid.greenD_of_ne_zero`.
- `PaperLib.Semigroup.PolycyclicMonoid.greenRClass_one_eq_range_posHom`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenRClass_elem`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenRClass_elem_eq_elem_one`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenRClass_elem_self`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenLClass_one_eq_range_star_posHom`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenLClass_elem`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenLClass_elem_eq_one_elem`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenLClass_elem_self`,
  `PaperLib.Semigroup.PolycyclicMonoid.isCombinatorial`,
  `PaperLib.Semigroup.PolycyclicMonoid.greenD_of_ne_zero`.
- `PaperLib.Semigroup.IsPolycyclicGeneratingSet.eq_irreducibles_greenRClass_one`,
  `PaperLib.Semigroup.eq_of_isPolycyclicGeneratingSet`,
  `PaperLib.MulEquiv.image_isPolycyclicGeneratingSet`, `PaperLib.MulEquiv.isPolycyclicMonoid`,
  `PaperLib.Semigroup.PolycyclicMonoid.nonempty_mulEquiv_iff_nonempty_equiv`,
  `PaperLib.Semigroup.PolycyclicMonoid.nonempty_mulEquiv_iff_cardinal_eq`,
  `PaperLib.Semigroup.existsUnique_cardinal_mulEquiv`, `PaperLib.Semigroup.finite_mul_eq_fiber`,
  `PaperLib.Semigroup.finite_mul_eq_fiber_of_ne_zero`.

## References

- M. Nivat and J.-F. Perrot, *Une généralisation du monoïde bicyclique*,
  C. R. Acad. Sci. Paris Sér. A–B **271** (1970), A824–A827.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*,
  World Scientific, 1998, doi:10.1142/3645.
- A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*,
  Progress in Mathematics, Birkhäuser, 1999, doi:10.1007/978-1-4612-1774-9.
- R. Exel, *Inverse semigroups and combinatorial $C^*$-algebras*,
  Bull. Braz. Math. Soc. (N.S.) **39** (2008), no. 2, 191–313, doi:10.1007/s00574-008-0080-7.
* Serhii Bardyla, *Classifying locally compact semitopological polycyclic monoids*,
  arXiv:1609.02865 (2016) (source licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.Semigroup

universe u v

namespace PaperLib

namespace Semigroup

/-! ### 1. Congruence-Freeness and Universal Isomorphism -/

namespace PolycyclicMonoid

private lemma exists_concat_of_ne_one {α : Type u} {w : FreeMonoid α} (hw : w ≠ 1) :
    ∃ (w' : FreeMonoid α) (g : α), w = w' * FreeMonoid.of g := by
  rcases List.eq_nil_or_concat w.toList with hnil | ⟨l', g, hconcat⟩
  · exact False.elim (hw (FreeMonoid.ext hnil))
  · exact ⟨FreeMonoid.ofList l', g, by
      rw [← FreeMonoid.ofList_toList w, hconcat, List.concat_eq_append, FreeMonoid.ofList_append,
        FreeMonoid.ofList_singleton]⟩

private lemma not_of_eq_mul_mul_of_ne {α : Type u} {h g : α} (hhg : h ≠ g) (q : FreeMonoid α) :
    ¬ ∃ p : FreeMonoid α, FreeMonoid.of h = p * (q * FreeMonoid.of g) := by
  rintro ⟨p, hp⟩
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) hp
  simp only [FreeMonoid.toList_of, FreeMonoid.toList_mul, List.length_singleton,
    List.length_append] at hlen
  have hp1 : p = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  have hq1 : q = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  rw [hp1, hq1, one_mul, one_mul, FreeMonoid.of_injective.eq_iff] at hp; exact hhg hp

private lemma not_mul_of_eq_mul_of_ne {α : Type u} {h g : α} (hhg : h ≠ g) (q : FreeMonoid α) :
    ¬ ∃ r : FreeMonoid α, q * FreeMonoid.of g = r * FreeMonoid.of h := by
  rintro ⟨r, hr⟩
  have hl := congrArg FreeMonoid.toList hr
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
  exact hhg (List.singleton_inj.mp (List.append_inj_right' hl rfl)).symm

private lemma con_eq_top_of_elem_rel_zero {α : Type u} {c : Con (PolycyclicMonoid α)}
    {u v : FreeMonoid α} (h : c (elem u v) 0) : c = ⊤ := by
  have h10 : c 1 0 := by
    have hmul := c.mul (c.mul (c.refl (posHom u)) h) (c.refl (star (posHom v)))
    have hlhs : posHom u * elem u v * star (posHom v) = 1 := by
      rw [← star_posHom_mul_posHom u v, ← mul_assoc, posHom_mul_star_posHom_self u, one_mul,
        posHom_mul_star_posHom_self v]
    rwa [hlhs, mul_zero, zero_mul] at hmul
  exact le_antisymm le_top fun x y _ ↦ c.trans
    (by simpa only [mul_one, mul_zero] using c.mul (c.refl x) h10)
    (c.symm (by simpa only [mul_one, mul_zero] using c.mul (c.refl y) h10))

private lemma con_eq_top_of_elem_rel_elem_of_ne_left {α : Type u} [Nontrivial α]
    {c : Con (PolycyclicMonoid α)} {u₁ v₁ u₂ v₂ : FreeMonoid α}
    (h : c (elem u₁ v₁) (elem u₂ v₂)) (hu : u₁ ≠ u₂) : c = ⊤ := by
  have hsub : ∀ {a₁ b₁ a₂ b₂ : FreeMonoid α}, c (elem a₁ b₁) (elem a₂ b₂) →
      ∀ q : FreeMonoid α, a₂ = q * a₁ → q ≠ 1 → c = ⊤ := fun {a₁ b₁ a₂ b₂} h' q hq hq_ne ↦ by
    subst hq; rcases exists_concat_of_ne_one hq_ne with ⟨q', g, rfl⟩
    obtain ⟨h'', hh''⟩ := exists_ne g
    have h1 : c (elem 1 b₁) (elem (q' * FreeMonoid.of g) b₂) := by
      have hmul := c.mul (c.refl (posHom a₁)) h'
      rwa [posHom_apply, elem_mul_elem_same, elem_mul_elem_of_mul_left, mul_one] at hmul
    have h2 : c (elem 1 (FreeMonoid.of h'' * b₁)) 0 := by
      have hmul := c.mul (c.refl (gen h'')) h1
      have hlhs : gen h'' * elem 1 b₁ = elem 1 (FreeMonoid.of h'' * b₁) := by
        simpa only [gen_def, mul_one] using elem_mul_elem_of_mul_right 1 (FreeMonoid.of h'') 1 b₁
      have hrhs : gen h'' * elem (q' * FreeMonoid.of g) b₂ = 0 := by
        rw [gen_def]; exact elem_mul_elem_eq_zero_of_not_exists (not_of_eq_mul_mul_of_ne hh'' q')
          (not_mul_of_eq_mul_of_ne hh'' q')
      rwa [hlhs, hrhs] at hmul
    exact con_eq_top_of_elem_rel_zero h2
  by_cases hq : ∃ q : FreeMonoid α, u₂ = q * u₁
  · rcases hq with ⟨q, hq⟩; exact hsub h q hq (fun hq1 ↦ hu (by rw [hq, hq1, one_mul]))
  · by_cases hp : ∃ p : FreeMonoid α, u₁ = p * u₂
    · rcases hp with ⟨p, hp⟩
      exact hsub (c.symm h) p hp (fun hp1 ↦ hu (by rw [hp, hp1, one_mul]))
    · have hmul := c.mul (c.refl (posHom u₁)) h
      rw [posHom_apply, elem_mul_elem_same, elem_mul_elem_eq_zero_of_not_exists hp hq] at hmul
      exact con_eq_top_of_elem_rel_zero hmul

/-- **Congruence-freeness of $\mathcal{P}_\alpha$**: whenever $|\alpha| \ge 2$, the only
multiplicative congruences on `PolycyclicMonoid α` are `⊥` and `⊤`. -/
theorem con_eq_bot_or_top {α : Type u} [Nontrivial α] (c : Con (PolycyclicMonoid α)) :
    c = ⊥ ∨ c = ⊤ := by
  by_cases hc : c = ⊥
  · exact Or.inl hc
  · right
    have hne : ∃ a b : PolycyclicMonoid α, c a b ∧ a ≠ b := by
      by_contra hnot; push Not at hnot; exact hc (le_antisymm (fun x y hxy ↦ hnot x y hxy) bot_le)
    obtain ⟨a, b, hab, hne_ab⟩ := hne
    cases a with
    | zero => cases b with
      | zero => exact False.elim (hne_ab rfl)
      | elem _ _ => exact con_eq_top_of_elem_rel_zero (c.symm hab)
    | elem u₁ v₁ => cases b with
      | zero => exact con_eq_top_of_elem_rel_zero hab
      | elem u₂ v₂ =>
        by_cases hu : u₁ = u₂
        · subst hu; have hv : v₁ ≠ v₂ := fun hv ↦ hne_ab (by rw [hv])
          have hstar := InverseSemigroup.star_rel_of_rel c hab
          rw [star_elem, star_elem] at hstar
          exact con_eq_top_of_elem_rel_elem_of_ne_left hstar hv
        · exact con_eq_top_of_elem_rel_elem_of_ne_left hab hu

/-- Functorial multiplicative equivalence `PolycyclicMonoid α ≃* PolycyclicMonoid β` induced by a
bijection `e : α ≃ β`. -/
@[expose] noncomputable def congr {α : Type u} {β : Type v} (e : α ≃ β) :
    PolycyclicMonoid α ≃* PolycyclicMonoid β where
  toFun | .zero => 0
        | .elem u v => elem (FreeMonoid.freeMonoidCongr e u) (FreeMonoid.freeMonoidCongr e v)
  invFun | .zero => 0
         | .elem u v =>
           elem ((FreeMonoid.freeMonoidCongr e).symm u) ((FreeMonoid.freeMonoidCongr e).symm v)
  left_inv x := by
    cases x with | zero => rfl | elem _ _ => simp only [_root_.MulEquiv.symm_apply_apply]
  right_inv y := by
    cases y with | zero => rfl | elem _ _ => simp only [_root_.MulEquiv.apply_symm_apply]
  map_mul' x y := by
    cases x with
    | zero => rw [zero_eq, zero_mul, zero_mul]
    | elem u v => cases y with
      | zero => rw [zero_eq, mul_zero, mul_zero]
      | elem w z =>
        let φ := FreeMonoid.freeMonoidCongr e
        by_cases hp : ∃ p : FreeMonoid α, v = p * w
        · rcases hp with ⟨p, rfl⟩; rw [elem_mul_elem_of_mul_right]
          change elem (φ u) (φ (p * z)) = elem (φ u) (φ (p * w)) * elem (φ w) (φ z)
          rw [map_mul, map_mul, elem_mul_elem_of_mul_right]
        · by_cases hq : ∃ q : FreeMonoid α, w = q * v
          · rcases hq with ⟨q, rfl⟩; rw [elem_mul_elem_of_mul_left]
            change elem (φ (q * u)) (φ z) = elem (φ u) (φ v) * elem (φ (q * v)) (φ z)
            rw [map_mul, map_mul, elem_mul_elem_of_mul_left]
          · rw [elem_mul_elem_eq_zero_of_not_exists hp hq]
            have hp' : ¬ ∃ p' : FreeMonoid β, φ v = p' * φ w := fun ⟨p', hp'⟩ ↦
              hp ⟨φ.symm p', φ.injective (by rw [map_mul, φ.apply_symm_apply, hp'])⟩
            have hq' : ¬ ∃ q' : FreeMonoid β, φ w = q' * φ v := fun ⟨q', hq'⟩ ↦
              hq ⟨φ.symm q', φ.injective (by rw [map_mul, φ.apply_symm_apply, hq'])⟩
            exact (elem_mul_elem_eq_zero_of_not_exists hp' hq').symm

/-- Definitional formula for `PolycyclicMonoid.congr`. -/
lemma congr_def {α : Type u} {β : Type v} (e : α ≃ β) (x : PolycyclicMonoid α) :
    congr e x = match x with
      | .zero => 0
      | .elem u v => elem (FreeMonoid.freeMonoidCongr e u) (FreeMonoid.freeMonoidCongr e v) := rfl

/-- `PolycyclicMonoid.congr` maps `0` to `0`. -/
@[simp, grind =] theorem congr_zero {α : Type u} {β : Type v} (e : α ≃ β) :
    congr e (0 : PolycyclicMonoid α) = 0 := rfl

/-- `PolycyclicMonoid.congr` maps `elem u v`. -/
@[simp, grind =] theorem congr_elem {α : Type u} {β : Type v} (e : α ≃ β) (u v : FreeMonoid α) :
    congr e (elem u v) =
      elem (FreeMonoid.freeMonoidCongr e u) (FreeMonoid.freeMonoidCongr e v) := rfl

/-- `PolycyclicMonoid.congr` maps `gen a` to `gen (e a)`. -/
@[simp, grind =] theorem congr_gen {α : Type u} {β : Type v} (e : α ≃ β) (a : α) :
    congr e (gen a) = gen (e a) := rfl

/-- `PolycyclicMonoid.congr` commutes with `star`. -/
@[simp, grind =] theorem congr_star {α : Type u} {β : Type v} (e : α ≃ β)
    (x : PolycyclicMonoid α) : congr e (star x) = star (congr e x) :=
  InverseSemigroup.map_star (congr e).toMulHom x

end PolycyclicMonoid

section UniversalIsomorphism
variable {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}

private lemma freeMonoidLift_mul_star_self (hΛ : IsPolycyclicGeneratingSet Λ) (w : FreeMonoid Λ) :
    FreeMonoid.lift Subtype.val w * star (FreeMonoid.lift Subtype.val w) = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, star_one, mul_one]
  | of_mul x _ ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, star_mul, mul_assoc, ← mul_assoc _ (star _), ih,
      one_mul, hΛ.mul_star_self x.property]

private lemma freeMonoidLift_mul_star_eq_zero_aux (hΛ : IsPolycyclicGeneratingSet Λ) :
    ∀ (n : ℕ) (v w : FreeMonoid Λ), w.toList.length ≤ n →
      (¬ ∃ p : FreeMonoid Λ, v = p * w) → (¬ ∃ q : FreeMonoid Λ, w = q * v) →
      FreeMonoid.lift Subtype.val v * star (FreeMonoid.lift Subtype.val w) = 0
  | 0, v, w, hw_len, hp, _ => False.elim <| hp ⟨v, by
      have hw1 : w = 1 :=
        FreeMonoid.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw_len))
      rw [hw1, mul_one]⟩
  | n + 1, v, w, hw_len, hp, hq => by
    by_cases hv1 : v = 1
    · exact False.elim (hq ⟨w, by rw [hv1, mul_one]⟩)
    · by_cases hw1 : w = 1
      · exact False.elim (hp ⟨v, by rw [hw1, mul_one]⟩)
      · rcases PolycyclicMonoid.exists_concat_of_ne_one hv1 with ⟨v', x, rfl⟩
        rcases PolycyclicMonoid.exists_concat_of_ne_one hw1 with ⟨w', y, rfl⟩
        by_cases hxy : x = y
        · subst hxy
          have hw'_len : w'.toList.length ≤ n := by
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
              List.length_singleton] at hw_len; omega
          simp only [map_mul, FreeMonoid.lift_eval_of, star_mul, mul_assoc]
          rw [← mul_assoc x.val, hΛ.mul_star_self x.property, one_mul]
          exact freeMonoidLift_mul_star_eq_zero_aux hΛ n v' w' hw'_len
            (fun ⟨p, hp'⟩ ↦ hp ⟨p, by rw [hp', mul_assoc]⟩)
            (fun ⟨q, hq'⟩ ↦ hq ⟨q, by rw [hq', mul_assoc]⟩)
        · simp only [map_mul, FreeMonoid.lift_eval_of, star_mul, mul_assoc]
          rw [← mul_assoc x.val, hΛ.mul_star_eq_zero_of_ne x.property y.property (fun h ↦ hxy
              (Subtype.ext h)),
            zero_mul, mul_zero]

private lemma freeMonoidLift_mul_star_eq_zero (hΛ : IsPolycyclicGeneratingSet Λ)
    {v w : FreeMonoid Λ} (hp : ¬ ∃ p : FreeMonoid Λ, v = p * w)
    (hq : ¬ ∃ q : FreeMonoid Λ, w = q * v) :
    FreeMonoid.lift Subtype.val v * star (FreeMonoid.lift Subtype.val w) = 0 :=
  freeMonoidLift_mul_star_eq_zero_aux hΛ w.toList.length v w le_rfl hp hq

private lemma polycyclicEval_map_mul (hΛ : IsPolycyclicGeneratingSet Λ)
    (a b : PolycyclicMonoid Λ) :
    (match a * b with
        | .zero => (0 : S)
        | .elem r s => star (FreeMonoid.lift Subtype.val r) * FreeMonoid.lift Subtype.val s) =
      (match a with
          | .zero => (0 : S)
          | .elem u v => star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v) *
        (match b with
          | .zero => (0 : S)
          | .elem w z =>
            star (FreeMonoid.lift Subtype.val w) * FreeMonoid.lift Subtype.val z) := by
  let φ := FreeMonoid.lift (Subtype.val : Λ → S)
  cases a with
  | zero => rw [PolycyclicMonoid.zero_eq, zero_mul, zero_mul]
  | elem u v => cases b with
    | zero => rw [PolycyclicMonoid.zero_eq, mul_zero, mul_zero]
    | elem w z =>
      by_cases hp : ∃ p : FreeMonoid Λ, v = p * w
      · rcases hp with ⟨p, rfl⟩; rw [PolycyclicMonoid.elem_mul_elem_of_mul_right]
        calc star (φ u) * φ (p * z) = star (φ u) * (φ p * (φ w * star (φ w))) * φ z := by
              rw [freeMonoidLift_mul_star_self hΛ w, mul_one, map_mul, mul_assoc]
          _ = (star (φ u) * φ (p * w)) * (star (φ w) * φ z) := by
              rw [map_mul]; simp only [mul_assoc]
      · by_cases hq : ∃ q : FreeMonoid Λ, w = q * v
        · rcases hq with ⟨q, rfl⟩; rw [PolycyclicMonoid.elem_mul_elem_of_mul_left]
          calc star (φ (q * u)) * φ z = star (φ u) * ((φ v * star (φ v)) * star (φ q)) * φ z := by
                rw [freeMonoidLift_mul_star_self hΛ v, one_mul, map_mul, star_mul, mul_assoc]
            _ = (star (φ u) * φ v) * (star (φ (q * v)) * φ z) := by
                rw [map_mul, star_mul]; simp only [mul_assoc]
        · rw [PolycyclicMonoid.elem_mul_elem_eq_zero_of_not_exists hp hq]
          calc (0 : S) = star (φ u) * (φ v * star (φ w)) * φ z := by
                rw [freeMonoidLift_mul_star_eq_zero hΛ hp hq, mul_zero, zero_mul]
            _ = (star (φ u) * φ v) * (star (φ w) * φ z) := by simp only [mul_assoc]

private lemma polycyclicEval_bijective (hΛ : IsPolycyclicGeneratingSet Λ) :
    Function.Bijective (fun x : PolycyclicMonoid Λ ↦ match x with
      | .zero => (0 : S)
      | .elem u v => star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v) := by
  let f : PolycyclicMonoid Λ →* S :=
    { toFun := fun x ↦ match x with
        | .zero => 0
        | .elem u v => star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v
      map_one' := by
        change star (FreeMonoid.lift Subtype.val (1 : FreeMonoid Λ)) *
          FreeMonoid.lift Subtype.val (1 : FreeMonoid Λ) = 1
        rw [map_one, star_one, one_mul]
      map_mul' := polycyclicEval_map_mul hΛ }
  have hgen : ∀ x : Λ, f (PolycyclicMonoid.gen x) = x.val := fun x ↦ by
    change star (FreeMonoid.lift Subtype.val (1 : FreeMonoid Λ)) *
      FreeMonoid.lift Subtype.val (FreeMonoid.of x) = x.val
    rw [map_one, star_one, one_mul, FreeMonoid.lift_eval_of]
  have hsurj : Function.Surjective f := fun y ↦
    hΛ.isGeneratingSet.induction_on (fun x hx ↦ ⟨_, hgen ⟨x, hx⟩⟩)
      (fun x hx ↦ ⟨star (PolycyclicMonoid.gen ⟨x, hx⟩), by
        rw [show f (star (PolycyclicMonoid.gen ⟨x, hx⟩)) =
            star (f (PolycyclicMonoid.gen ⟨x, hx⟩)) from
            InverseSemigroup.map_star f.toMulHom (PolycyclicMonoid.gen ⟨x, hx⟩), hgen]⟩)
      (fun _ _ ⟨a', ha⟩ ⟨b', hb⟩ ↦ ⟨a' * b', by rw [map_mul, ha, hb]⟩) y
  have hinj : Function.Injective f := by
    have _ : Nontrivial Λ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hΛ.nontrivial
      exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
    have hker : Con.ker f.toMulHom = ⊥ := by
      rcases PolycyclicMonoid.con_eq_bot_or_top (Con.ker f.toMulHom) with hbot | htop
      · exact hbot
      · have h01 : Con.ker f.toMulHom (0 : PolycyclicMonoid Λ) 1 := htop ▸ trivial
        rw [Con.ker_rel, show f.toMulHom 0 = 0 from rfl,
          show f.toMulHom 1 = 1 from map_one f] at h01
        exact False.elim (hΛ.zero_ne_one h01)
    intro a b hab
    have hrel : Con.ker f.toMulHom a b := (Con.ker_rel f.toMulHom).mpr hab; rwa [hker] at hrel
  exact ⟨hinj, hsurj⟩

/-- **Universal polycyclic isomorphism**: any polycyclic generating set $\Lambda \subseteq S$
induces `PolycyclicMonoid Λ ≃* S` sending `0 ↦ 0` and `elem u v ↦ u_S^* * v_S`. -/
@[expose] noncomputable def polycyclicEvalMulEquiv (hΛ : IsPolycyclicGeneratingSet Λ) :
    PolycyclicMonoid Λ ≃* S :=
  { Equiv.ofBijective (fun x : PolycyclicMonoid Λ ↦ match x with
      | .zero => 0
      | .elem u v => star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v)
      (by exact polycyclicEval_bijective hΛ) with
    map_mul' := by exact polycyclicEval_map_mul hΛ }

variable (hΛ : IsPolycyclicGeneratingSet Λ)
/-- Definitional formula for `PaperLib.Semigroup.polycyclicEvalMulEquiv`. -/
theorem polycyclicEvalMulEquiv_def (x : PolycyclicMonoid Λ) :
    polycyclicEvalMulEquiv hΛ x = match x with
      | .zero => 0
      | .elem u v => star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v := rfl

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `0` to `0`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_zero : polycyclicEvalMulEquiv hΛ 0 = 0 := rfl

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `1` to `1`. -/
theorem polycyclicEvalMulEquiv_one : polycyclicEvalMulEquiv hΛ 1 = 1 :=
  map_one (polycyclicEvalMulEquiv hΛ)

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `PolycyclicMonoid.gen x` to `(x : S)`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_gen (x : Λ) :
    polycyclicEvalMulEquiv hΛ (PolycyclicMonoid.gen x) = (x : S) := by
  rw [PolycyclicMonoid.gen_def, polycyclicEvalMulEquiv_def]
  simp only [map_one, star_one, one_mul, FreeMonoid.lift_eval_of]

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` commutes with `star`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_star (x : PolycyclicMonoid Λ) :
    polycyclicEvalMulEquiv hΛ (star x) = star (polycyclicEvalMulEquiv hΛ x) :=
  InverseSemigroup.map_star (polycyclicEvalMulEquiv hΛ).toMulHom x

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` evaluates `PolycyclicMonoid.posHom u`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_posHom (u : FreeMonoid Λ) :
    polycyclicEvalMulEquiv hΛ (PolycyclicMonoid.posHom u) = FreeMonoid.lift Subtype.val u := by
  rw [PolycyclicMonoid.posHom_apply, polycyclicEvalMulEquiv_def]
  simp only [map_one, star_one, one_mul]

/-- `PaperLib.Semigroup.polycyclicEvalMulEquiv` evaluates `PolycyclicMonoid.elem u v`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_elem (u v : FreeMonoid Λ) :
    polycyclicEvalMulEquiv hΛ (PolycyclicMonoid.elem u v) =
      star (FreeMonoid.lift Subtype.val u) * FreeMonoid.lift Subtype.val v := rfl

/-- The inverse of `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `0` to `0`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_symm_zero :
    (polycyclicEvalMulEquiv hΛ).symm 0 = 0 :=
  (polycyclicEvalMulEquiv hΛ).symm_apply_eq.mpr (polycyclicEvalMulEquiv_zero hΛ).symm

/-- The inverse of `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `1` to `1`. -/
theorem polycyclicEvalMulEquiv_symm_one : (polycyclicEvalMulEquiv hΛ).symm 1 = 1 :=
  map_one (polycyclicEvalMulEquiv hΛ).symm

/-- The inverse of `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `(x : S)` to
`PolycyclicMonoid.gen x`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_symm_gen (x : Λ) :
    (polycyclicEvalMulEquiv hΛ).symm (x : S) = PolycyclicMonoid.gen x :=
  (polycyclicEvalMulEquiv hΛ).symm_apply_eq.mpr (polycyclicEvalMulEquiv_gen hΛ x).symm

/-- The inverse of `PaperLib.Semigroup.polycyclicEvalMulEquiv` maps `x ∈ Λ` to
`PolycyclicMonoid.gen ⟨x, hx⟩`. -/
theorem polycyclicEvalMulEquiv_symm_of_mem {x : S} (hx : x ∈ Λ) :
    (polycyclicEvalMulEquiv hΛ).symm x = PolycyclicMonoid.gen ⟨x, hx⟩ :=
  polycyclicEvalMulEquiv_symm_gen hΛ ⟨x, hx⟩

/-- The inverse of `PaperLib.Semigroup.polycyclicEvalMulEquiv` commutes with `star`. -/
@[simp, grind =] theorem polycyclicEvalMulEquiv_symm_star (x : S) :
    (polycyclicEvalMulEquiv hΛ).symm (star x) = star ((polycyclicEvalMulEquiv hΛ).symm x) :=
  InverseSemigroup.map_star (polycyclicEvalMulEquiv hΛ).symm.toMulHom x

/-- **Uniqueness of the universal isomorphism**: any semigroup homomorphism
`g : PolycyclicMonoid Λ →ₙ* S` satisfying `g (PolycyclicMonoid.gen x) = (x : S)` coincides with
`PaperLib.Semigroup.polycyclicEvalMulEquiv hΛ`. -/
theorem polycyclicEvalMulEquiv_unique (g : PolycyclicMonoid Λ →ₙ* S)
    (hg : ∀ x : Λ, g (PolycyclicMonoid.gen x) = (x : S)) (a : PolycyclicMonoid Λ) :
    g a = polycyclicEvalMulEquiv hΛ a := by
  have _ : Nontrivial Λ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hΛ.nontrivial
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  refine (PolycyclicMonoid.isPolycyclicGeneratingSet_genSet (α := Λ)).isGeneratingSet.induction_on
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun u v hu hv ↦ ?_) a
  · obtain ⟨x, rfl⟩ := PolycyclicMonoid.mem_genSet_iff.mp hz; rw [hg x, polycyclicEvalMulEquiv_gen]
  · obtain ⟨x, rfl⟩ := PolycyclicMonoid.mem_genSet_iff.mp hz
    rw [InverseSemigroup.map_star g, polycyclicEvalMulEquiv_star, hg x, polycyclicEvalMulEquiv_gen]
  · rw [map_mul, map_mul, hu, hv]

end UniversalIsomorphism

/-- Every abstract polycyclic monoid is congruence-free. -/
theorem IsPolycyclicMonoid.con_eq_bot_or_top {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] (c : Con S) : c = ⊥ ∨ c = ⊤ := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  have _ : Nontrivial Λ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hΛ.nontrivial
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  let e := polycyclicEvalMulEquiv hΛ
  rcases PolycyclicMonoid.con_eq_bot_or_top (c.comap e e.map_mul') with hbot | htop
  · refine Or.inl (le_antisymm (fun x y hxy ↦ ?_) bot_le)
    have hrel : (c.comap e e.map_mul') (e.symm x) (e.symm y) := by
      simpa only [Con.comap_rel, _root_.MulEquiv.apply_symm_apply] using hxy
    rw [hbot] at hrel; exact e.symm.injective hrel
  · refine Or.inr (le_antisymm le_top fun x y _ ↦ ?_)
    have hrel : (c.comap e e.map_mul') (e.symm x) (e.symm y) := htop ▸ trivial
    simpa only [Con.comap_rel, _root_.MulEquiv.apply_symm_apply] using hrel

/-! ### 2. Positive Submonoid, Green's Classes, Rank Invariance, and Finite Fibers -/

section PositiveSubmonoidAndGreenClasses

/-- The positive submonoid $S^+ = \langle \Lambda \rangle$ generated by $\Lambda \subseteq S$. -/
@[expose] def posSubmonoid {S : Type u} [Monoid S] (Λ : Set S) : Submonoid S := Submonoid.closure Λ

/-- Definitional formula for `PaperLib.Semigroup.posSubmonoid`. -/
lemma posSubmonoid_def {S : Type u} [Monoid S] (Λ : Set S) :
    posSubmonoid Λ = Submonoid.closure Λ := rfl

/-- Membership in `PaperLib.Semigroup.posSubmonoid Λ` coincides with `Submonoid.closure Λ`. -/
@[grind =] theorem mem_posSubmonoid_iff {S : Type u} [Monoid S] {Λ : Set S} {x : S} :
    x ∈ posSubmonoid Λ ↔ x ∈ Submonoid.closure Λ := Iff.rfl

/-- Every element of `Λ` belongs to `PaperLib.Semigroup.posSubmonoid Λ`. -/
theorem mem_posSubmonoid_of_mem {S : Type u} [Monoid S] {Λ : Set S} {x : S} (hx : x ∈ Λ) :
    x ∈ posSubmonoid Λ := Submonoid.subset_closure hx

/-- The generating set `Λ` is contained in the carrier of `PaperLib.Semigroup.posSubmonoid Λ`. -/
theorem subset_posSubmonoid {S : Type u} [Monoid S] (Λ : Set S) :
    Λ ⊆ (posSubmonoid Λ : Set S) := Submonoid.subset_closure

/-- An element belongs to `PaperLib.Semigroup.posSubmonoid Λ` iff it is a `FreeMonoid.lift`
image. -/
theorem mem_posSubmonoid_iff_exists_freeMonoid {S : Type u} [Monoid S] {Λ : Set S} {x : S} :
    x ∈ posSubmonoid Λ ↔ ∃ u : FreeMonoid Λ, FreeMonoid.lift Subtype.val u = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction hx using Submonoid.closure_induction with
    | mem y hy => exact ⟨FreeMonoid.of ⟨y, hy⟩, rfl⟩
    | one => exact ⟨1, map_one _⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁⟩ := ih₁; obtain ⟨u₂, hu₂⟩ := ih₂
      exact ⟨u₁ * u₂, by rw [map_mul, hu₁, hu₂]⟩
  · rintro ⟨u, rfl⟩; induction u using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact Submonoid.one_mem _
    | of_mul c _ ih =>
      rw [map_mul, FreeMonoid.lift_eval_of]
      exact Submonoid.mul_mem _ (mem_posSubmonoid_of_mem c.property) ih

private lemma posSubmonoid_lift_coe {S : Type u} [Monoid S] (Λ : Set S) (u : FreeMonoid Λ) :
    ((FreeMonoid.lift (fun x : Λ ↦
        (⟨x.val, mem_posSubmonoid_of_mem x.property⟩ : posSubmonoid Λ)) u :
      posSubmonoid Λ) : S) = FreeMonoid.lift Subtype.val u :=
  FreeMonoid.hom_map_lift (posSubmonoid Λ).subtype _ u

section WithGeneratingSet
variable {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}

/-- Every element of the positive submonoid $S^+$ satisfies $u u^* = 1$. -/
theorem mul_star_self_of_mem_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ) {u : S}
    (hu : u ∈ posSubmonoid Λ) : u * star u = 1 := by
  induction hu using Submonoid.closure_induction with
  | mem _ hx => exact hΛ.mul_star_self hx
  | one => rw [star_one, mul_one]
  | mul a b _ _ ha hb =>
    calc (a * b) * star (a * b) = a * (b * star b) * star a := by simp only [star_mul, mul_assoc]
      _ = a * star a := by rw [hb, mul_one]
      _ = 1 := ha

/-- Every element of the positive submonoid $S^+$ is nonzero. -/
theorem ne_zero_of_mem_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ) {u : S}
    (hu : u ∈ posSubmonoid Λ) : u ≠ 0 := fun hu0 ↦ by
  have h1 := mul_star_self_of_mem_posSubmonoid hΛ hu
  rw [hu0, zero_mul] at h1; exact hΛ.zero_ne_one h1

private lemma star_mul_pos_mul_star (hΛ : IsPolycyclicGeneratingSet Λ) {u v : S}
    (hv : v ∈ posSubmonoid Λ) : (star u * v) * star (star u * v) = star u * u := by
  calc (star u * v) * star (star u * v) = star u * (v * star v) * u := by
        simp only [star_mul, star_star, mul_assoc]
    _ = star u * u := by rw [mul_star_self_of_mem_posSubmonoid hΛ hv, mul_one]

private lemma star_mul_pos_star_mul (hΛ : IsPolycyclicGeneratingSet Λ) {u v : S}
    (hu : u ∈ posSubmonoid Λ) : star (star u * v) * (star u * v) = star v * v := by
  calc star (star u * v) * (star u * v) = star v * (u * star u) * v := by
        simp only [star_mul, star_star, mul_assoc]
    _ = star v * v := by rw [mul_star_self_of_mem_posSubmonoid hΛ hu, mul_one]

private lemma posSubmonoid_lift_bijective (hΛ : IsPolycyclicGeneratingSet Λ) :
    Function.Bijective
      (FreeMonoid.lift (fun x : Λ ↦
          (⟨x.val, mem_posSubmonoid_of_mem x.property⟩ : posSubmonoid Λ))) := by
  refine ⟨fun u v huv ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hval : FreeMonoid.lift Subtype.val u = FreeMonoid.lift Subtype.val v := by
      rw [← posSubmonoid_lift_coe Λ u, ← posSubmonoid_lift_coe Λ v, huv]
    rw [← polycyclicEvalMulEquiv_posHom hΛ u, ← polycyclicEvalMulEquiv_posHom hΛ v] at hval
    exact PolycyclicMonoid.posHom_injective ((polycyclicEvalMulEquiv hΛ).injective hval)
  · obtain ⟨u, rfl⟩ := mem_posSubmonoid_iff_exists_freeMonoid.mp hx
    exact ⟨u, Subtype.ext (posSubmonoid_lift_coe Λ u)⟩

/-- Canonical monoid isomorphism $\Lambda^* \simeq^* S^+$ onto the positive submonoid. -/
noncomputable def posSubmonoidMulEquiv (hΛ : IsPolycyclicGeneratingSet Λ) :
    FreeMonoid Λ ≃* posSubmonoid Λ :=
  _root_.MulEquiv.ofBijective
    (FreeMonoid.lift fun x : Λ ↦ (⟨x.val, mem_posSubmonoid_of_mem x.property⟩ : posSubmonoid Λ))
    (by exact posSubmonoid_lift_bijective hΛ)

/-- Definitional formula for `PaperLib.Semigroup.posSubmonoidMulEquiv`. -/
lemma posSubmonoidMulEquiv_def (hΛ : IsPolycyclicGeneratingSet Λ) (u : FreeMonoid Λ) :
    (posSubmonoidMulEquiv hΛ u : S) = FreeMonoid.lift Subtype.val u := posSubmonoid_lift_coe Λ u

/-- Coercion of `PaperLib.Semigroup.posSubmonoidMulEquiv hΛ u` to `S`. -/
@[simp, grind =] theorem coe_posSubmonoidMulEquiv (hΛ : IsPolycyclicGeneratingSet Λ)
    (u : FreeMonoid Λ) :
    ((posSubmonoidMulEquiv hΛ u : posSubmonoid Λ) : S) = FreeMonoid.lift Subtype.val u :=
  posSubmonoid_lift_coe Λ u

/-- `PaperLib.Semigroup.posSubmonoidMulEquiv` maps `FreeMonoid.of x` to
`⟨x.1, Submonoid.subset_closure x.2⟩`. -/
theorem posSubmonoidMulEquiv_of (hΛ : IsPolycyclicGeneratingSet Λ) (x : Λ) :
    posSubmonoidMulEquiv hΛ (FreeMonoid.of x) = ⟨x.val, Submonoid.subset_closure x.property⟩ :=
  Subtype.ext (by rw [coe_posSubmonoidMulEquiv, FreeMonoid.lift_eval_of])

/-- Inverse of `PaperLib.Semigroup.posSubmonoidMulEquiv` maps
`⟨x.1, Submonoid.subset_closure x.2⟩` to `FreeMonoid.of x`. -/
theorem posSubmonoidMulEquiv_symm_of (hΛ : IsPolycyclicGeneratingSet Λ) (x : Λ) :
    (posSubmonoidMulEquiv hΛ).symm ⟨x.val, Submonoid.subset_closure x.property⟩ = FreeMonoid.of x :=
  (posSubmonoidMulEquiv hΛ).symm_apply_eq.mpr (posSubmonoidMulEquiv_of hΛ x).symm

/-- `polycyclicEvalMulEquiv` on `PolycyclicMonoid.posHom u` equals the coercion of
`posSubmonoidMulEquiv hΛ u`. -/
theorem polycyclicEvalMulEquiv_posHom_eq_posSubmonoidMulEquiv (hΛ : IsPolycyclicGeneratingSet Λ)
    (u : FreeMonoid Λ) :
    polycyclicEvalMulEquiv hΛ (PolycyclicMonoid.posHom u) = (posSubmonoidMulEquiv hΛ u : S) := by
  rw [polycyclicEvalMulEquiv_posHom, coe_posSubmonoidMulEquiv]

/-- Uniqueness of normal-form components in $S$: for $u_1, v_1, u_2, v_2 \in S^+$,
$u_1^* v_1 = u_2^* v_2 \iff u_1 = u_2 \land v_1 = v_2$. -/
theorem star_mul_eq_star_mul_iff_of_mem_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ)
    {u₁ v₁ u₂ v₂ : posSubmonoid Λ} :
    star (u₁ : S) * (v₁ : S) = star (u₂ : S) * (v₂ : S) ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have heq : polycyclicEvalMulEquiv hΛ
        (PolycyclicMonoid.elem ((posSubmonoidMulEquiv hΛ).symm u₁)
          ((posSubmonoidMulEquiv hΛ).symm v₁)) =
      polycyclicEvalMulEquiv hΛ
        (PolycyclicMonoid.elem ((posSubmonoidMulEquiv hΛ).symm u₂)
          ((posSubmonoidMulEquiv hΛ).symm v₂)) := by
    rw [polycyclicEvalMulEquiv_elem, polycyclicEvalMulEquiv_elem,
      ← coe_posSubmonoidMulEquiv hΛ ((posSubmonoidMulEquiv hΛ).symm u₁),
      ← coe_posSubmonoidMulEquiv hΛ ((posSubmonoidMulEquiv hΛ).symm v₁),
      ← coe_posSubmonoidMulEquiv hΛ ((posSubmonoidMulEquiv hΛ).symm u₂),
      ← coe_posSubmonoidMulEquiv hΛ ((posSubmonoidMulEquiv hΛ).symm v₂)]
    simp only [_root_.MulEquiv.apply_symm_apply, h]
  rcases PolycyclicMonoid.elem_inj.mp ((polycyclicEvalMulEquiv hΛ).injective heq) with ⟨hu, hv⟩
  exact ⟨(posSubmonoidMulEquiv hΛ).symm.injective hu, (posSubmonoidMulEquiv hΛ).symm.injective hv⟩

/-- **Unique normal form in $S \setminus \{0\}$**: every nonzero $x \in S$ admits a unique
$(u, v) \in S^+ \times S^+$ with $u^* v = x$. -/
theorem existsUnique_posSubmonoid_normalForm (hΛ : IsPolycyclicGeneratingSet Λ) {x : S}
    (hx : x ≠ 0) :
    ∃! p : posSubmonoid Λ × posSubmonoid Λ, star (p.1 : S) * (p.2 : S) = x := by
  let e := polycyclicEvalMulEquiv hΛ
  have hy0 : e.symm x ≠ 0 := fun h ↦ hx <| by
    simpa only [e.apply_symm_apply] using
      (congrArg e h).trans (MulEquiv.map_zero_of_mulZeroClass e)
  cases hy : e.symm x with
  | zero => exact False.elim (hy0 hy)
  | elem u v =>
    have hxy : star (posSubmonoidMulEquiv hΛ u : S) * (posSubmonoidMulEquiv hΛ v : S) = x := by
      simpa only [e, coe_posSubmonoidMulEquiv, polycyclicEvalMulEquiv_elem] using
        (e.symm_apply_eq.mp hy).symm
    refine ⟨(posSubmonoidMulEquiv hΛ u, posSubmonoidMulEquiv hΛ v), hxy, fun ⟨q₁, q₂⟩ hq ↦ ?_⟩
    have hpair := (star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp (hq.trans hxy.symm)
    exact Prod.ext hpair.1 hpair.2

/-- An element $x \in S$ belongs to the positive submonoid $S^+$ iff $x x^* = 1$. -/
theorem mem_posSubmonoid_iff_mul_star_eq_one (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} :
    x ∈ posSubmonoid Λ ↔ x * star x = 1 := by
  refine ⟨mul_star_self_of_mem_posSubmonoid hΛ, fun hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hΛ.zero_ne_one (by simpa only [h0, zero_mul] using hx)
  obtain ⟨⟨u, v⟩, huv, -⟩ := existsUnique_posSubmonoid_normalForm hΛ hx0
  have hu_mul : star (u : S) * (u : S) = star ((1 : posSubmonoid Λ) : S) * (1 : posSubmonoid Λ) :=
    (star_mul_pos_mul_star hΛ v.property).symm.trans
      (by rw [huv, hx, OneMemClass.coe_one, star_one, one_mul])
  have hu1 : u = 1 := ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp hu_mul).1
  rw [← huv, hu1, OneMemClass.coe_one, star_one, one_mul]; exact v.property

/-- An element $x \in S$ belongs to $S^+$ iff $x \mathrel{\mathcal{R}} 1$. -/
theorem mem_posSubmonoid_iff_greenR_one (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} :
    x ∈ posSubmonoid Λ ↔ _root_.Semigroup.GreenR x 1 := by
  rw [mem_posSubmonoid_iff_mul_star_eq_one hΛ, InverseSemigroup.greenR_iff_mul_star_eq,
    star_one, mul_one]

/-- Green's $\mathcal{R}$-class of $1$ coincides with the positive submonoid $S^+$. -/
theorem greenRClass_one_eq_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ) :
    _root_.Semigroup.greenRClass (1 : S) = (posSubmonoid Λ : Set S) :=
  Set.ext fun _ ↦ (mem_posSubmonoid_iff_greenR_one hΛ).symm

/-- `Monoid.rightUnitSubmonoid S` coincides with `PaperLib.Semigroup.posSubmonoid Λ`. -/
theorem rightUnitSubmonoid_eq_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ) :
    Monoid.rightUnitSubmonoid S = posSubmonoid Λ :=
  SetLike.ext fun _ ↦ (mem_posSubmonoid_iff_greenR_one hΛ).symm

/-- For $u \in S^+$, the $\mathcal{R}$-class $\mathcal{R}_{u^*}$ equals $u^* S^+$. -/
theorem greenRClass_star_pos (hΛ : IsPolycyclicGeneratingSet Λ) {u : S} (hu : u ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenRClass (star u) = (star u * ·) '' (posSubmonoid Λ : Set S) := by
  ext x
  rw [_root_.Semigroup.mem_greenRClass_iff, InverseSemigroup.greenR_iff_mul_star_eq, star_star]
  refine ⟨fun hx ↦ ?_, fun ⟨v, hv, hxv⟩ ↦ hxv ▸ star_mul_pos_mul_star hΛ hv⟩
  have huu_ne : star u * u ≠ 0 := fun h0 ↦ hΛ.zero_ne_one <| by
    calc (0 : S) = u * (star u * u) * star u := by rw [h0, mul_zero, zero_mul]
      _ = (u * star u) * (u * star u) := by simp only [mul_assoc]
      _ = 1 := by rw [mul_star_self_of_mem_posSubmonoid hΛ hu, one_mul]
  have hx_ne : x ≠ 0 := fun hx0 ↦ huu_ne (by simpa only [hx0, zero_mul] using hx.symm)
  obtain ⟨⟨u', v'⟩, huv', -⟩ := existsUnique_posSubmonoid_normalForm hΛ hx_ne
  have hxx : star (u' : S) * (u' : S) =
      star ((⟨u, hu⟩ : posSubmonoid Λ) : S) * (⟨u, hu⟩ : posSubmonoid Λ) := by
    rw [← star_mul_pos_mul_star hΛ v'.property, huv', hx]
  have hu_eq : u' = ⟨u, hu⟩ := ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp hxx).1
  exact ⟨v'.val, v'.property, by rw [← huv', hu_eq]⟩

/-- For $u, v \in S^+$, $\mathcal{R}_{u^* v} = \mathcal{R}_{u^*}$. -/
theorem greenRClass_star_mul_pos (hΛ : IsPolycyclicGeneratingSet Λ) {u v : S}
    (hu : u ∈ posSubmonoid Λ) (hv : v ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenRClass (star u * v) = _root_.Semigroup.greenRClass (star u) := by
  have hmem : star u * v ∈ _root_.Semigroup.greenRClass (star u) := by
    rw [greenRClass_star_pos hΛ hu]; exact ⟨v, hv, rfl⟩
  exact Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans hmem, fun hx ↦ hx.trans hmem.symm⟩

/-- Distinct elements $u_1, u_2 \in S^+$ generate distinct $\mathcal{R}$-classes
$\mathcal{R}_{u_1^*} \ne \mathcal{R}_{u_2^*}$. -/
theorem greenRClass_star_pos_inj (hΛ : IsPolycyclicGeneratingSet Λ) {u₁ u₂ : S}
    (hu₁ : u₁ ∈ posSubmonoid Λ) (hu₂ : u₂ ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenRClass (star u₁) = _root_.Semigroup.greenRClass (star u₂) ↔
      u₁ = u₂ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : star u₁ ∈ _root_.Semigroup.greenRClass (star u₂) := by
    rw [← hEq]; exact _root_.Semigroup.GreenR.refl _
  have heq : star u₁ * u₁ = star u₂ * u₂ := by
    simpa only [_root_.Semigroup.mem_greenRClass_iff, InverseSemigroup.greenR_iff_mul_star_eq,
      star_star] using hmem
  exact congrArg Subtype.val
    ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ (u₁ := ⟨u₁, hu₁⟩) (v₁ := ⟨u₁, hu₁⟩)
      (u₂ := ⟨u₂, hu₂⟩) (v₂ := ⟨u₂, hu₂⟩)).mp heq).1

/-- An element $x \in S$ belongs to $(S^+)^*$ iff $x^* x = 1$. -/
theorem mem_image_star_posSubmonoid_iff_star_mul_eq_one (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} :
    x ∈ star '' (posSubmonoid Λ : Set S) ↔ star x * x = 1 := by
  refine ⟨?_, fun hx ↦ ⟨star x, ?_, star_star x⟩⟩
  · rintro ⟨u, hu, rfl⟩; rw [star_star]; exact mul_star_self_of_mem_posSubmonoid hΛ hu
  · rwa [SetLike.mem_coe, mem_posSubmonoid_iff_mul_star_eq_one hΛ, star_star]

/-- An element $x \in S$ belongs to $(S^+)^*$ iff $x \mathrel{\mathcal{L}} 1$. -/
theorem mem_image_star_posSubmonoid_iff_greenL_one (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} :
    x ∈ star '' (posSubmonoid Λ : Set S) ↔ _root_.Semigroup.GreenL x 1 := by
  rw [mem_image_star_posSubmonoid_iff_star_mul_eq_one hΛ, InverseSemigroup.greenL_iff_star_mul_eq,
    star_one, mul_one]

/-- Green's $\mathcal{L}$-class of $1$ coincides with $(S^+)^*$. -/
theorem greenLClass_one_eq_image_star_posSubmonoid (hΛ : IsPolycyclicGeneratingSet Λ) :
    _root_.Semigroup.greenLClass (1 : S) = star '' (posSubmonoid Λ : Set S) :=
  Set.ext fun _ ↦ (mem_image_star_posSubmonoid_iff_greenL_one hΛ).symm

/-- For $v \in S^+$, the $\mathcal{L}$-class $\mathcal{L}_v$ equals $(S^+)^* v$. -/
theorem greenLClass_pos (hΛ : IsPolycyclicGeneratingSet Λ) {v : S} (hv : v ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenLClass v = (· * v) '' (star '' (posSubmonoid Λ : Set S)) := by
  ext x; rw [_root_.Semigroup.mem_greenLClass_iff, InverseSemigroup.greenL_iff_star_mul_eq]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmem : star x ∈ _root_.Semigroup.greenRClass (star v) := by
      rwa [_root_.Semigroup.mem_greenRClass_iff, InverseSemigroup.greenR_iff_mul_star_eq,
        star_star, star_star]
    rw [greenRClass_star_pos hΛ hv] at hmem
    obtain ⟨u, hu, hux⟩ := hmem
    exact ⟨star u, ⟨u, hu, rfl⟩, by simpa only [star_mul, star_star] using congrArg star hux⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact star_mul_pos_star_mul hΛ hu

/-- For $u, v \in S^+$, $\mathcal{L}_{u^* v} = \mathcal{L}_v$. -/
theorem greenLClass_star_mul_pos (hΛ : IsPolycyclicGeneratingSet Λ) {u v : S}
    (hu : u ∈ posSubmonoid Λ) (hv : v ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenLClass (star u * v) = _root_.Semigroup.greenLClass v := by
  have hmem : star u * v ∈ _root_.Semigroup.greenLClass v := by
    rw [greenLClass_pos hΛ hv]; exact ⟨star u, ⟨u, hu, rfl⟩, rfl⟩
  exact Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans hmem, fun hx ↦ hx.trans hmem.symm⟩

/-- Distinct elements $v_1, v_2 \in S^+$ generate distinct $\mathcal{L}$-classes
$\mathcal{L}_{v_1} \ne \mathcal{L}_{v_2}$. -/
theorem greenLClass_pos_inj (hΛ : IsPolycyclicGeneratingSet Λ) {v₁ v₂ : S}
    (hv₁ : v₁ ∈ posSubmonoid Λ) (hv₂ : v₂ ∈ posSubmonoid Λ) :
    _root_.Semigroup.greenLClass v₁ = _root_.Semigroup.greenLClass v₂ ↔ v₁ = v₂ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : v₁ ∈ _root_.Semigroup.greenLClass v₂ := by
    rw [← hEq]; exact _root_.Semigroup.GreenL.refl _
  have heq : star v₁ * v₁ = star v₂ * v₂ := by
    simpa only [_root_.Semigroup.mem_greenLClass_iff,
      InverseSemigroup.greenL_iff_star_mul_eq] using hmem
  exact congrArg Subtype.val
    ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ (u₁ := ⟨v₁, hv₁⟩) (v₁ := ⟨v₁, hv₁⟩)
      (u₂ := ⟨v₂, hv₂⟩) (v₂ := ⟨v₂, hv₂⟩)).mp heq).1

end WithGeneratingSet

/-- In any inverse semigroup, $\mathcal{R}_{u^* u} = \mathcal{R}_{u^*}$. -/
theorem greenRClass_star_mul_self {T : Type u} [InverseSemigroup T] (u : T) :
    _root_.Semigroup.greenRClass (star u * u) = _root_.Semigroup.greenRClass (star u) := by
  have hr : _root_.Semigroup.GreenR (star u) (star u * u) := by
    simpa only [star_star] using InverseSemigroup.greenR_mul_star_self (star u)
  exact Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans hr.symm, fun hx ↦ hx.trans hr⟩

/-- Every nonzero $x \in S$ has $\mathcal{R}_x = \mathcal{R}_{u^*} = \mathcal{R}_{u^* u}$
for some $u \in S^+$. -/
theorem exists_mem_posSubmonoid_greenRClass_eq {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ≠ 0) :
    ∃ u ∈ posSubmonoid Λ,
      _root_.Semigroup.greenRClass x = _root_.Semigroup.greenRClass (star u) ∧
      _root_.Semigroup.greenRClass (star u) = _root_.Semigroup.greenRClass (star u * u) := by
  obtain ⟨⟨u, v⟩, huv, -⟩ := existsUnique_posSubmonoid_normalForm hΛ hx
  exact ⟨u.val, u.property, by rw [← huv, greenRClass_star_mul_pos hΛ u.property v.property],
    (greenRClass_star_mul_self u.val).symm⟩

/-- Every nonzero $x \in S$ has $\mathcal{R}_x = \mathcal{R}_{u^*}$ for a unique $u \in S^+$. -/
theorem existsUnique_mem_posSubmonoid_greenRClass_eq {S : Type u} [InverseMonoidWithZero S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ≠ 0) :
    ∃! u : S, u ∈ posSubmonoid Λ ∧
      _root_.Semigroup.greenRClass x = _root_.Semigroup.greenRClass (star u) := by
  obtain ⟨u, hu, hru, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hx
  exact ⟨u, ⟨hu, hru⟩, fun _ ⟨hu', hru'⟩ ↦
    (greenRClass_star_pos_inj hΛ hu' hu).mp (hru'.symm.trans hru)⟩

/-- In any inverse semigroup, $\mathcal{L}_{v^* v} = \mathcal{L}_v$. -/
theorem greenLClass_star_mul_self_right {T : Type u} [InverseSemigroup T] (v : T) :
    _root_.Semigroup.greenLClass (star v * v) = _root_.Semigroup.greenLClass v := by
  have hl : _root_.Semigroup.GreenL v (star v * v) := InverseSemigroup.greenL_star_mul_self v
  exact Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans hl.symm, fun hx ↦ hx.trans hl⟩

/-- Every nonzero $x \in S$ has $\mathcal{L}_x = \mathcal{L}_v = \mathcal{L}_{v^* v}$
for some $v \in S^+$. -/
theorem exists_mem_posSubmonoid_greenLClass_eq {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ≠ 0) :
    ∃ v ∈ posSubmonoid Λ,
      _root_.Semigroup.greenLClass x = _root_.Semigroup.greenLClass v ∧
      _root_.Semigroup.greenLClass v = _root_.Semigroup.greenLClass (star v * v) := by
  obtain ⟨⟨u, v⟩, huv, -⟩ := existsUnique_posSubmonoid_normalForm hΛ hx
  exact ⟨v.val, v.property, by rw [← huv, greenLClass_star_mul_pos hΛ u.property v.property],
    (greenLClass_star_mul_self_right v.val).symm⟩

/-- Every nonzero $x \in S$ has $\mathcal{L}_x = \mathcal{L}_v$ for a unique $v \in S^+$. -/
theorem existsUnique_mem_posSubmonoid_greenLClass_eq {S : Type u} [InverseMonoidWithZero S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) {x : S} (hx : x ≠ 0) :
    ∃! v : S, v ∈ posSubmonoid Λ ∧
      _root_.Semigroup.greenLClass x = _root_.Semigroup.greenLClass v := by
  obtain ⟨v, hv, hlv, -⟩ := exists_mem_posSubmonoid_greenLClass_eq hΛ hx
  exact ⟨v, ⟨hv, hlv⟩, fun _ ⟨hv', hlv'⟩ ↦
    (greenLClass_pos_inj hΛ hv' hv).mp (hlv'.symm.trans hlv)⟩

/-- Every polycyclic monoid is combinatorial ($\mathcal{H} = \Delta$). -/
theorem IsPolycyclicMonoid.isCombinatorial {T : Type u} [InverseMonoidWithZero T]
    [IsPolycyclicMonoid T] : _root_.Semigroup.IsCombinatorial T := by
  obtain ⟨Γ, hΓ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := T)
  intro a b hab; by_cases ha : a = 0
  · subst ha; exact (greenR_zero_left.mp hab.greenR).symm
  · have hb : b ≠ 0 := fun hb0 ↦ ha (greenR_zero_right.mp (hb0 ▸ hab.greenR))
    obtain ⟨⟨u₁, v₁⟩, huv₁, -⟩ := existsUnique_posSubmonoid_normalForm hΓ ha
    obtain ⟨⟨u₂, v₂⟩, huv₂, -⟩ := existsUnique_posSubmonoid_normalForm hΓ hb
    have hR : star (u₁ : T) * (u₁ : T) = star (u₂ : T) * (u₂ : T) := by
      have hm := InverseSemigroup.greenR_iff_mul_star_eq.mp hab.greenR
      rwa [← huv₁, ← huv₂, star_mul_pos_mul_star hΓ v₁.property, star_mul_pos_mul_star hΓ
          v₂.property] at hm
    have hL : star (v₁ : T) * (v₁ : T) = star (v₂ : T) * (v₂ : T) := by
      have hm := InverseSemigroup.greenL_iff_star_mul_eq.mp hab.greenL
      rwa [← huv₁, ← huv₂, star_mul_pos_star_mul hΓ u₁.property, star_mul_pos_star_mul hΓ
          u₂.property] at hm
    rw [← huv₁, ← huv₂, ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΓ).mp hR).1,
      ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΓ).mp hL).1]

/-- Every polycyclic monoid is $0$-bisimple: all nonzero elements are $\mathcal{D}$-related. -/
theorem IsPolycyclicMonoid.greenD_of_ne_zero {T : Type u} [InverseMonoidWithZero T]
    [IsPolycyclicMonoid T] {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) : _root_.Semigroup.GreenD a b := by
  obtain ⟨Γ, hΓ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := T)
  obtain ⟨⟨u₁, v₁⟩, huv₁, -⟩ := existsUnique_posSubmonoid_normalForm hΓ ha
  obtain ⟨⟨u₂, v₂⟩, huv₂, -⟩ := existsUnique_posSubmonoid_normalForm hΓ hb
  refine ⟨star (u₂ : T) * (v₁ : T), ?_, ?_⟩
  · rw [InverseSemigroup.greenL_iff_star_mul_eq, ← huv₁, star_mul_pos_star_mul hΓ u₁.property,
      star_mul_pos_star_mul hΓ u₂.property]
  · rw [InverseSemigroup.greenR_iff_mul_star_eq, ← huv₂, star_mul_pos_mul_star hΓ v₁.property,
      star_mul_pos_mul_star hΓ v₂.property]
end PositiveSubmonoidAndGreenClasses

section IntrinsicCharacterizationAndRank
private lemma freeMonoid_range_of_eq_irreducibles (α : Type u) :
    Set.range (FreeMonoid.of (α := α)) =
      {w : FreeMonoid α | w ≠ 1 ∧ ∀ y z : FreeMonoid α, w = y * z → y = 1 ∨ z = 1} := by
  ext w; rw [Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩; refine ⟨FreeMonoid.of_ne_one a, fun y z hyz ↦ ?_⟩
    have hlen := congrArg (fun x : FreeMonoid α ↦ x.toList.length) hyz
    simp only [FreeMonoid.toList_of, FreeMonoid.toList_mul, List.length_singleton,
      List.length_append] at hlen
    rcases Nat.eq_zero_or_pos y.toList.length with hy0 | _
    · exact Or.inl (FreeMonoid.ext (List.length_eq_zero_iff.mp hy0))
    · exact Or.inr (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  · rintro ⟨hw1, hirr⟩; rcases hlist : w.toList with _ | ⟨a, l⟩
    · exact False.elim (hw1 (FreeMonoid.ext hlist))
    · have hw_eq : w = FreeMonoid.of a * FreeMonoid.ofList l := by
        rw [← FreeMonoid.ofList_toList w, hlist, FreeMonoid.ofList_cons]
      rcases hirr (FreeMonoid.of a) (FreeMonoid.ofList l) hw_eq with ha1 | hl1
      · exact False.elim (FreeMonoid.of_ne_one a ha1)
      · exact ⟨a, by rw [hw_eq, hl1, mul_one]⟩

private lemma range_comp_of_eq_irreducibles {M : Type u} {α : Type u} [Monoid M]
    (f : FreeMonoid α →* M) (hf : Function.Injective f) (A : Set M)
    (hA : A = Set.range f) :
    Set.range (f ∘ FreeMonoid.of) =
      {x : M | x ∈ A ∧ x ≠ 1 ∧ ∀ y ∈ A, ∀ z ∈ A, x = y * z → y = 1 ∨ z = 1} := by
  subst hA; ext x; rw [Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨FreeMonoid.of a, rfl⟩, fun h1 ↦ FreeMonoid.of_ne_one a (hf (h1.trans f.map_one.symm)),
      ?_⟩
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hyz
    have heq : FreeMonoid.of a = y * z := hf (hyz.trans (map_mul f y z).symm)
    rcases ((freeMonoid_range_of_eq_irreducibles α).subset ⟨a, rfl⟩).2 y z heq with rfl | rfl
    exacts [Or.inl f.map_one, Or.inr f.map_one]
  · rintro ⟨⟨w, rfl⟩, hw1, hirr⟩
    have hw : w ∈ Set.range (FreeMonoid.of (α := α)) := by
      rw [freeMonoid_range_of_eq_irreducibles]
      refine ⟨fun hw ↦ hw1 (by rw [hw, map_one]), fun y z hyz ↦ ?_⟩
      rcases hirr (f y) ⟨y, rfl⟩ (f z) ⟨z, rfl⟩ (by rw [← map_mul, hyz]) with hy1 | hz1
      · exact Or.inl (hf (hy1.trans f.map_one.symm))
      · exact Or.inr (hf (hz1.trans f.map_one.symm))
    obtain ⟨a, rfl⟩ := hw; exact ⟨a, rfl⟩

/-- **Intrinsic characterization of the polycyclic generating set**: $\Lambda$ coincides with the
irreducibles of $\mathcal{R}_1(S)$. -/
theorem IsPolycyclicGeneratingSet.eq_irreducibles_greenRClass_one {S : Type u}
    [InverseMonoidWithZero S] {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) :
    Λ = {x : S | x ∈ _root_.Semigroup.greenRClass (1 : S) ∧ x ≠ 1 ∧
      ∀ y ∈ _root_.Semigroup.greenRClass (1 : S), ∀ z ∈ _root_.Semigroup.greenRClass (1 : S),
        x = y * z → y = 1 ∨ z = 1} := by
  have hf_inj : Function.Injective (FreeMonoid.lift (Subtype.val : Λ → S)) := fun u v h ↦
    (posSubmonoidMulEquiv hΛ).injective
      (Subtype.ext (by simpa only [coe_posSubmonoidMulEquiv] using h))
  have hR :
      _root_.Semigroup.greenRClass (1 : S) = Set.range (FreeMonoid.lift (Subtype.val : Λ → S)) := by
    rw [greenRClass_one_eq_posSubmonoid hΛ]
    exact Set.ext fun _ ↦ mem_posSubmonoid_iff_exists_freeMonoid
  rw [← range_comp_of_eq_irreducibles _ hf_inj _ hR]
  ext x; simp only [Set.mem_range, Function.comp_apply, FreeMonoid.lift_eval_of]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨c, hc⟩ ↦ hc ▸ c.property⟩

/-- **Uniqueness of the polycyclic generating set**: any two polycyclic generating sets of $S$
coincide. -/
theorem eq_of_isPolycyclicGeneratingSet {S : Type u} [InverseMonoidWithZero S] {Λ₁ Λ₂ : Set S}
    (h₁ : IsPolycyclicGeneratingSet Λ₁) (h₂ : IsPolycyclicGeneratingSet Λ₂) : Λ₁ = Λ₂ :=
  h₁.eq_irreducibles_greenRClass_one.trans h₂.eq_irreducibles_greenRClass_one.symm
end IntrinsicCharacterizationAndRank
end Semigroup

namespace MulEquiv
open PaperLib.Semigroup
/-- Multiplicative equivalences transport polycyclic generating sets to polycyclic generating sets.
-/
theorem image_isPolycyclicGeneratingSet {S : Type u} {T : Type v} [InverseMonoidWithZero S]
    [InverseMonoidWithZero T] (e : S ≃* T) {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) :
    IsPolycyclicGeneratingSet (e '' Λ) := by
  have hstar : ∀ z : S, e (star z) = star (e z) := InverseSemigroup.map_star e.toMulHom
  refine ⟨fun h01 ↦ hΛ.zero_ne_one (e.injective ?_), ?_, ?_, ?_⟩
  · rwa [MulEquiv.map_zero_of_mulZeroClass e, map_one]
  · rw [InverseMonoid.isGeneratingSet_iff, eq_top_iff]; intro y _
    have hy : e (e.symm y) ∈ Subsemigroup.closure (e '' Λ ∪ star '' (e '' Λ)) := by
      refine hΛ.isGeneratingSet.induction_on (p := fun a ↦
          e a ∈ Subsemigroup.closure (e '' Λ ∪ star '' (e '' Λ)))
        (fun a ha ↦ Subsemigroup.subset_closure (Or.inl ⟨a, ha, rfl⟩))
        (fun a ha ↦ by
          rw [hstar]; exact Subsemigroup.subset_closure (Or.inr ⟨e a, ⟨a, ha, rfl⟩, rfl⟩))
        (fun a b ha hb ↦ by rw [map_mul]; exact Subsemigroup.mul_mem _ ha hb) (e.symm y)
    rwa [e.apply_symm_apply] at hy
  · rintro _ ⟨x, hx, rfl⟩; rw [← hstar, ← map_mul, hΛ.mul_star_self hx, map_one]
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy
    rw [← hstar, ← map_mul, hΛ.mul_star_eq_zero_of_ne hx hy (fun h ↦ hxy (congrArg e h)),
      MulEquiv.map_zero_of_mulZeroClass e]

/-- The property of being a polycyclic monoid is invariant under multiplicative equivalence. -/
theorem isPolycyclicMonoid {S : Type u} {T : Type v} [InverseMonoidWithZero S]
    [InverseMonoidWithZero T] (e : S ≃* T) [hS : IsPolycyclicMonoid S] : IsPolycyclicMonoid T :=
  let ⟨Λ, hΛ⟩ := hS.exists_isPolycyclicGeneratingSet
  ⟨⟨e '' Λ, MulEquiv.image_isPolycyclicGeneratingSet e hΛ⟩⟩
end MulEquiv

namespace Semigroup
namespace PolycyclicMonoid
/-- For any alphabet `α`, Green's $\mathcal{R}$-class of `1 : PolycyclicMonoid α` is the range of
`PolycyclicMonoid.posHom`. -/
theorem greenRClass_one_eq_range_posHom (α : Type u) :
    _root_.Semigroup.greenRClass (1 : PolycyclicMonoid α) = Set.range (posHom (α := α)) := by
  ext x; rw [_root_.Semigroup.mem_greenRClass_iff, InverseSemigroup.greenR_iff_mul_star_eq,
    star_one, mul_one, Set.mem_range]
  cases x with
  | zero => exact ⟨fun h0 ↦ False.elim ((elem_ne_zero 1 1).symm h0),
      fun ⟨u, hu⟩ ↦ False.elim (posHom_ne_zero u hu)⟩
  | elem u v =>
    rw [star_elem, elem_mul_elem_same, one_def, elem_inj]
    refine ⟨fun ⟨hu1, _⟩ ↦ ⟨v, by rw [posHom_apply, hu1]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rw [posHom_apply, elem_inj] at hw; exact ⟨hw.1.symm, hw.1.symm⟩

/-- For any alphabet `α` and words `u v : FreeMonoid α`, Green's $\mathcal{R}$-class of `elem u v`
is `Set.range (elem u)`. -/
theorem greenRClass_elem {α : Type u} (u v : FreeMonoid α) :
    _root_.Semigroup.greenRClass (elem u v) = Set.range (elem u) := by
  ext x; rw [_root_.Semigroup.mem_greenRClass_iff, InverseSemigroup.greenR_iff_mul_star_eq,
    star_elem, elem_mul_elem_same, Set.mem_range]
  cases x with
  | zero =>
    rw [zero_eq, zero_mul]
    exact ⟨fun h ↦ False.elim ((elem_ne_zero u u).symm h),
      fun ⟨w, hw⟩ ↦ False.elim (elem_ne_zero u w hw)⟩
  | elem w₁ w₂ =>
    rw [star_elem, elem_mul_elem_same, elem_inj]
    refine ⟨fun ⟨hw, _⟩ ↦ ⟨w₂, by rw [hw]⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rw [elem_inj] at hz; exact ⟨hz.1.symm, hz.1.symm⟩

/-- For any alphabet `α` and words `u v : FreeMonoid α`, `elem u v` and `elem u 1` have the same
Green $\mathcal{R}$-class. -/
theorem greenRClass_elem_eq_elem_one {α : Type u} (u v : FreeMonoid α) :
    _root_.Semigroup.greenRClass (elem u v) = _root_.Semigroup.greenRClass (elem u 1) := by
  rw [greenRClass_elem, greenRClass_elem]

/-- For any alphabet `α` and word `u : FreeMonoid α`, `elem u u` and `elem u 1` have the same Green
$\mathcal{R}$-class. -/
theorem greenRClass_elem_self {α : Type u} (u : FreeMonoid α) :
    _root_.Semigroup.greenRClass (elem u u) = _root_.Semigroup.greenRClass (elem u 1) :=
  greenRClass_elem_eq_elem_one u u

/-- For any alphabet `α` and words `u v : FreeMonoid α`, Green's $\mathcal{L}$-class of `elem u v`
is `Set.range (fun w ↦ elem w v)`. -/
theorem greenLClass_elem {α : Type u} (u v : FreeMonoid α) :
    _root_.Semigroup.greenLClass (elem u v) = Set.range (fun w : FreeMonoid α ↦ elem w v) := by
  ext x; rw [_root_.Semigroup.mem_greenLClass_iff, InverseSemigroup.greenL_iff_star_mul_eq,
    star_elem, elem_mul_elem_same, Set.mem_range]
  cases x with
  | zero =>
    rw [zero_eq, mul_zero]
    exact ⟨fun h ↦ False.elim ((elem_ne_zero v v).symm h),
      fun ⟨w, hw⟩ ↦ False.elim (elem_ne_zero w v hw)⟩
  | elem w₁ w₂ =>
    rw [star_elem, elem_mul_elem_same, elem_inj]
    refine ⟨fun ⟨hw, _⟩ ↦ ⟨w₁, by rw [hw]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rw [elem_inj] at hw; exact ⟨hw.2.symm, hw.2.symm⟩

/-- For any alphabet `α`, Green's $\mathcal{L}$-class of `1 : PolycyclicMonoid α` is
`star '' Set.range posHom`. -/
theorem greenLClass_one_eq_range_star_posHom (α : Type u) :
    _root_.Semigroup.greenLClass (1 : PolycyclicMonoid α) =
      star '' Set.range (posHom (α := α)) := by
  rw [one_def, greenLClass_elem, ← Set.range_comp]
  rfl

/-- For any alphabet `α` and words `u v : FreeMonoid α`, `elem u v` and `elem 1 v` have the same
Green $\mathcal{L}$-class. -/
theorem greenLClass_elem_eq_one_elem {α : Type u} (u v : FreeMonoid α) :
    _root_.Semigroup.greenLClass (elem u v) = _root_.Semigroup.greenLClass (elem 1 v) := by
  rw [greenLClass_elem, greenLClass_elem]

/-- For any alphabet `α` and word `v : FreeMonoid α`, `elem v v` and `elem 1 v` have the same Green
$\mathcal{L}$-class. -/
theorem greenLClass_elem_self {α : Type u} (v : FreeMonoid α) :
    _root_.Semigroup.greenLClass (elem v v) = _root_.Semigroup.greenLClass (elem 1 v) :=
  greenLClass_elem_eq_one_elem v v

/-- For any alphabet `α`, `PolycyclicMonoid α` is combinatorial ($\mathcal{H} = \Delta$). -/
theorem isCombinatorial (α : Type u) : _root_.Semigroup.IsCombinatorial (PolycyclicMonoid α) := by
  intro a b hab
  cases a with
  | zero => exact (greenR_zero_left.mp hab.greenR).symm
  | elem u₁ v₁ =>
    cases b with
    | zero => exact greenR_zero_right.mp hab.greenR
    | elem u₂ v₂ =>
      have hR := InverseSemigroup.greenR_iff_mul_star_eq.mp hab.greenR
      rw [star_elem, star_elem, elem_mul_elem_same, elem_mul_elem_same, elem_inj] at hR
      have hL := InverseSemigroup.greenL_iff_star_mul_eq.mp hab.greenL
      rw [star_elem, star_elem, elem_mul_elem_same, elem_mul_elem_same, elem_inj] at hL
      rw [hR.1, hL.1]

/-- For any alphabet `α`, all nonzero elements of `PolycyclicMonoid α` are $\mathcal{D}$-related
($0$-bisimplicity). -/
theorem greenD_of_ne_zero {α : Type u} {a b : PolycyclicMonoid α} (ha : a ≠ 0) (hb : b ≠ 0) :
    _root_.Semigroup.GreenD a b := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | elem u₁ v₁ =>
    cases b with
    | zero => exact False.elim (hb rfl)
    | elem u₂ v₂ =>
      refine ⟨elem u₂ v₁, ?_, ?_⟩
      · rw [InverseSemigroup.greenL_iff_star_mul_eq, star_elem, star_elem,
          elem_mul_elem_same, elem_mul_elem_same]
      · rw [InverseSemigroup.greenR_iff_mul_star_eq, star_elem, star_elem,
          elem_mul_elem_same, elem_mul_elem_same]

private theorem genSet_eq_irreducibles (α : Type u) :
    genSet α = {x : PolycyclicMonoid α |
      x ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid α) ∧
      x ≠ 1 ∧ ∀ y ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid α),
        ∀ z ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid α), x = y * z →
          y = 1 ∨ z = 1} := by
  rw [genSet_def]
  exact range_comp_of_eq_irreducibles posHom posHom_injective _ (greenRClass_one_eq_range_posHom α)

private lemma mulEquiv_mem_irr {γ₁ : Type*} {γ₂ : Type*}
    (f : PolycyclicMonoid γ₁ ≃* PolycyclicMonoid γ₂) {x : PolycyclicMonoid γ₁}
    (hx : x ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₁) ∧ x ≠ 1 ∧
      ∀ y ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₁),
        ∀ z ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₁), x = y * z → y = 1 ∨ z = 1) :
    f x ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₂) ∧ f x ≠ 1 ∧
      ∀ y ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₂),
        ∀ z ∈ _root_.Semigroup.greenRClass (1 : PolycyclicMonoid γ₂),
          f x = y * z → y = 1 ∨ z = 1 := by
  refine ⟨?_, fun h1 ↦ hx.2.1 (f.injective (h1.trans (map_one f).symm)), fun u hu v hv huv ↦ ?_⟩
  · rw [_root_.Semigroup.mem_greenRClass_iff, ← map_one f, f.greenR_iff]; exact hx.1
  · rw [_root_.Semigroup.mem_greenRClass_iff, ← map_one f, ← f.apply_symm_apply u,
      f.greenR_iff] at hu
    rw [_root_.Semigroup.mem_greenRClass_iff, ← map_one f, ← f.apply_symm_apply v,
      f.greenR_iff] at hv
    have hxyz : x = f.symm u * f.symm v :=
      f.injective (by rw [map_mul, f.apply_symm_apply, f.apply_symm_apply, huv])
    rcases hx.2.2 (f.symm u) hu (f.symm v) hv hxyz with hsu | hsv
    · exact Or.inl (by simpa only [f.apply_symm_apply, map_one] using congrArg f hsu)
    · exact Or.inr (by simpa only [f.apply_symm_apply, map_one] using congrArg f hsv)

/-- **Unrestricted isomorphism classification of $\mathcal{P}_\alpha$**:
`PolycyclicMonoid α ≃* PolycyclicMonoid β` exists iff `α ≃ β` exists. -/
theorem nonempty_mulEquiv_iff_nonempty_equiv {α : Type u} {β : Type v} :
    Nonempty (PolycyclicMonoid α ≃* PolycyclicMonoid β) ↔ Nonempty (α ≃ β) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨σ⟩ ↦ ⟨congr σ⟩⟩
  have hImg : e '' genSet α = genSet β := by
    rw [genSet_eq_irreducibles α, genSet_eq_irreducibles β]
    ext y; rw [Set.mem_image]; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact mulEquiv_mem_irr e hx
    · exact ⟨e.symm y, mulEquiv_mem_irr e.symm hy, e.apply_symm_apply y⟩
  let eqα : α ≃ genSet α := Equiv.ofBijective (fun a ↦ ⟨gen a, gen_mem_genSet a⟩)
    ⟨fun _ _ h ↦ gen_injective (congrArg Subtype.val h),
      fun y ↦ let ⟨a, ha⟩ := mem_genSet_iff.mp y.property; ⟨a, Subtype.ext ha⟩⟩
  let eqβ : β ≃ genSet β := Equiv.ofBijective (fun b ↦ ⟨gen b, gen_mem_genSet b⟩)
    ⟨fun _ _ h ↦ gen_injective (congrArg Subtype.val h),
      fun y ↦ let ⟨b, hb⟩ := mem_genSet_iff.mp y.property; ⟨b, Subtype.ext hb⟩⟩
  let eqSet : genSet α ≃ genSet β :=
    ⟨fun x ↦ ⟨e x.val, hImg ▸ ⟨x.val, x.property, rfl⟩⟩,
      fun y ↦ ⟨e.symm y.val, by
        have hy : y.val ∈ e '' genSet α := hImg.symm ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy; simpa only [← hxy, e.symm_apply_apply] using hx⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext
          (e.apply_symm_apply y.val)⟩
  exact ⟨(eqα.trans eqSet).trans eqβ.symm⟩

/-- Same-universe cardinal classification of $\mathcal{P}_\alpha$:
`PolycyclicMonoid α ≃* PolycyclicMonoid β` exists iff `Cardinal.mk α = Cardinal.mk β`. -/
theorem nonempty_mulEquiv_iff_cardinal_eq {α β : Type u} :
    Nonempty (PolycyclicMonoid α ≃* PolycyclicMonoid β) ↔ Cardinal.mk α = Cardinal.mk β :=
  nonempty_mulEquiv_iff_nonempty_equiv.trans Cardinal.eq.symm
end PolycyclicMonoid
/-- **Unique cardinal rank invariant**: every abstract polycyclic monoid `S` is isomorphic to
`CardinalPolycyclicMonoid κ` for a unique cardinal `κ` with `2 ≤ κ`. -/
theorem existsUnique_cardinal_mulEquiv (S : Type u) [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] :
    ∃! κ : Cardinal.{u}, 2 ≤ κ ∧ Nonempty (S ≃* CardinalPolycyclicMonoid κ) := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  let κ : Cardinal.{u} := Cardinal.mk Λ
  obtain ⟨σ⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_out] : Cardinal.mk Λ = Cardinal.mk κ.out)
  let e : S ≃* CardinalPolycyclicMonoid κ :=
    (polycyclicEvalMulEquiv hΛ).symm.trans (PolycyclicMonoid.congr σ)
  refine ⟨κ, ⟨hΛ.two_le_card, ⟨e⟩⟩, fun κ' ⟨_, ⟨e'⟩⟩ ↦ ?_⟩
  have heq : Nonempty (CardinalPolycyclicMonoid κ' ≃* CardinalPolycyclicMonoid κ) :=
    ⟨e'.symm.trans e⟩
  rwa [PolycyclicMonoid.nonempty_mulEquiv_iff_cardinal_eq, Cardinal.mk_out, Cardinal.mk_out] at heq

/-- For any nonzero elements `a, b, c` in an abstract polycyclic monoid `S`,
`{x : S | a * x * b = c}` is finite. -/
theorem finite_mul_eq_fiber {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    {a b c : S} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {x : S | a * x * b = c}.Finite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  let e := polycyclicEvalMulEquiv hΛ
  have nz : ∀ {z : S}, z ≠ 0 → e.symm z ≠ 0 := fun hz h ↦ hz <| by
    simpa only [e.apply_symm_apply] using
      (congrArg e h).trans (MulEquiv.map_zero_of_mulZeroClass e)
  refine ((PolycyclicMonoid.finite_mul_eq_fiber (nz ha) (nz hb) (nz hc)).image e).subset
    fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact e.injective (by simpa only [map_mul, e.apply_symm_apply] using hx)

/-- For any elements `a, b, c` with `c ≠ 0` in an abstract polycyclic monoid `S`,
`{x : S | a * x * b = c}` is finite. -/
theorem finite_mul_eq_fiber_of_ne_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] {a b c : S} (hc : c ≠ 0) :
    {x : S | a * x * b = c}.Finite := by
  by_cases ha : a = 0
  · exact Set.finite_empty.subset fun _ hx ↦ hc (by
      rw [Set.mem_ofPred_eq] at hx; rw [← hx, ha, zero_mul, zero_mul])
  · by_cases hb : b = 0
    · exact Set.finite_empty.subset fun _ hx ↦ hc (by
        rw [Set.mem_ofPred_eq] at hx; rw [← hx, hb, mul_zero])
    · exact finite_mul_eq_fiber ha hb hc
end Semigroup

end PaperLib
