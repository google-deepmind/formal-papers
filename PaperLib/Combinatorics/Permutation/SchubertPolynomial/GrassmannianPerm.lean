module

public import PaperLib.Combinatorics.Permutation.SchubertPolynomial.IntPerm
public import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Outer Automorphisms, Shift Automorphisms, and Grassmannian Permutations of $\mathbb{Z}$

This module develops the outer involution $\omega$ and the integer-shift automorphism $\gamma^m$
of the infinite symmetric group $\mathcal{S}_{\mathbb{Z}}$, together with Grassmannian
permutations (permutations with at most one descent, at $0$) and their order-preserving bijection
onto Mathlib's canonical `YoungDiagram` type.

## Main definitions

- `PaperLib.Combinatorics.IntPerm.w0Inf`, `omegaPerm`, `omega`: the involution
  $w_\circ^\infty(i) = 1 - i$ and the outer automorphism $\omega$ of $\mathcal{S}_{\mathbb{Z}}$.
- `PaperLib.Combinatorics.IntPerm.shiftPerm`, `gammaPow`: the integer-shift automorphism
  $\gamma^m(w)(i) = m + w(i - m)$ on $\mathrm{Bij}(\mathbb{Z})$ and $\mathcal{S}_{\mathbb{Z}}$.
- `PaperLib.Combinatorics.IntPerm.IsGrassmannian`, `toYoungDiagram`, `ofYoungDiagram`,
  `grassmannianEquivYoungDiagram`: Grassmannian permutations and their bijection with
  `YoungDiagram`.

## Main results

- `PaperLib.Combinatorics.IntPerm.w0Inf_notMem_symmZ`, `omega_simpleReflection`, `length_omega`,
  `not_isInner_omega`, `natCast_bruhatRank_omega`, `bruhatRank_omega_diag`,
  `omega_le_omega_iff`: outer-automorphism, length, shifted Bruhat rank, and Bruhat-order
  properties of $\omega$.
- `PaperLib.Combinatorics.IntPerm.gammaPow_zero`, `gammaPow_add`, `gammaPow_simpleReflection`,
  `length_gammaPow`, `bruhatRank_gammaPow`, `gammaPow_le_gammaPow_iff`,
  `exists_nat_gammaPow_mem_symmPos`: Coxeter length, shifted Bruhat rank, and positive-shift
  properties of $\gamma^m$.
- `PaperLib.Combinatorics.IntPerm.ofYoungDiagram_apply_nonpos`, `ofYoungDiagram_apply_pos`,
  `omega_ofYoungDiagram`, `bruhatRank_ofYoungDiagram_zero`,
  `ofYoungDiagram_le_ofYoungDiagram_iff`: explicit formulas, transpose duality under $\omega$,
  and Bruhat-order embedding of Young diagrams.

## References

- W. Fulton, *Flags, Schubert polynomials, degeneracy loci, and determinantal formulas*,
  Duke Math. J. 65 (1992), 381–420. DOI: 10.1215/s0012-7094-92-06516-1.
- S. Billey and M. Haiman, *Schubert Polynomials for the Classical Groups*,
  J. Amer. Math. Soc. 8 (1995), 443–482. DOI: 10.1090/s0894-0347-1995-1290232-1.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995. DOI: 10.1093/oso/9780198534891.001.0001.
- W. Fulton, *Young Tableaux*, Cambridge University Press, 1996.
  DOI: 10.1017/cbo9780511626241.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: 10.1017/cbo9780511609589.
-/

public section

namespace PaperLib.Combinatorics.IntPerm

section OuterAndShiftAutomorphisms

/-- The involution $w_\circ^\infty \in \mathrm{Bij}(\mathbb{Z})$ defined by
$w_\circ^\infty(i) = 1 - i$. -/
@[expose] def w0Inf : Equiv.Perm ℤ where
  toFun i := 1 - i
  invFun i := 1 - i
  left_inv i := by dsimp; omega
  right_inv i := by dsimp; omega

@[simp, grind =] lemma w0Inf_apply (i : ℤ) : w0Inf i = 1 - i := rfl

@[simp] lemma w0Inf_symm : w0Inf.symm = w0Inf := rfl

@[simp] lemma w0Inf_inv : w0Inf⁻¹ = w0Inf := rfl

@[simp] lemma w0Inf_mul_self : w0Inf * w0Inf = 1 := by ext i; simp [Equiv.Perm.mul_apply]

/-- The involution $w_\circ^\infty$ does not belong to $\mathcal{S}_{\mathbb{Z}}$. -/
theorem w0Inf_notMem_symmZ : w0Inf ∉ symmZ := fun h ↦ by
  have huniv : {i : ℤ | w0Inf i ≠ i} = Set.univ := by
    ext i; simp only [Set.mem_ofPred_eq, w0Inf_apply, Set.mem_univ, iff_true]; omega
  rw [mem_symmZ_iff, huniv] at h; exact Set.infinite_univ h

/-- Conjugation by $w_\circ^\infty$ on $\mathrm{Bij}(\mathbb{Z})$:
$\omega(w)(i) = 1 - w(1 - i)$. -/
@[expose] def omegaPerm : Equiv.Perm ℤ ≃* Equiv.Perm ℤ where
  toFun w := w0Inf * w * w0Inf
  invFun w := w0Inf * w * w0Inf
  left_inv _ := by ext _; simp [Equiv.Perm.mul_apply]
  right_inv _ := by ext _; simp [Equiv.Perm.mul_apply]
  map_mul' _ _ := by ext _; simp [Equiv.Perm.mul_apply]

@[simp, grind =] lemma omegaPerm_apply (w : Equiv.Perm ℤ) (i : ℤ) :
    omegaPerm w i = 1 - w (1 - i) := rfl

@[simp] lemma omegaPerm_symm : omegaPerm.symm = omegaPerm := rfl

@[simp] lemma omegaPerm_omegaPerm (w : Equiv.Perm ℤ) : omegaPerm (omegaPerm w) = w :=
  omegaPerm.left_inv w

lemma omegaPerm_mem_symmZ {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) : omegaPerm w ∈ symmZ :=
  (hw.image (fun i ↦ 1 - i)).subset fun i hi ↦ ⟨1 - i,
    fun hfix ↦ hi (by rw [omegaPerm_apply, hfix]; omega), by dsimp; omega⟩

/-- The outer involution $\omega : \mathcal{S}_{\mathbb{Z}} \simeq^* \mathcal{S}_{\mathbb{Z}}$
given by conjugation by $w_\circ^\infty$. -/
@[expose] def omega : symmZ ≃* symmZ where
  toFun w := ⟨omegaPerm w.val, omegaPerm_mem_symmZ w.property⟩
  invFun w := ⟨omegaPerm w.val, omegaPerm_mem_symmZ w.property⟩
  left_inv w := Subtype.ext (omegaPerm_omegaPerm w.val)
  right_inv w := Subtype.ext (omegaPerm_omegaPerm w.val)
  map_mul' u v := Subtype.ext (omegaPerm.map_mul u.val v.val)

@[simp, grind =] lemma omega_coe (w : symmZ) : (omega w : Equiv.Perm ℤ) = omegaPerm w.val := rfl

@[simp, grind =] lemma omega_apply (w : symmZ) (i : ℤ) :
    (omega w : Equiv.Perm ℤ) i = 1 - w.val (1 - i) := rfl

@[simp] lemma omega_symm : omega.symm = omega := rfl

@[simp] lemma omega_omega (w : symmZ) : omega (omega w) = w := omega.left_inv w

@[simp]
lemma omega_simpleReflection (k : ℤ) : omega (simpleReflection k) = simpleReflection (-k) := by
  ext i; simp only [omega_apply, coe_simpleReflection]
  by_cases h1 : i = -k
  · subst h1; have h : 1 - -k = k + 1 := by omega
    rw [h, Equiv.swap_apply_right, Equiv.swap_apply_left]; omega
  · by_cases h2 : i = -k + 1
    · subst h2; have h : 1 - (-k + 1) = k := by omega
      rw [h, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne h1 h2]; omega

/-- Conjugation by $w_\circ^\infty$ preserves Coxeter length: $\ell(\omega(w)) = \ell(w)$. -/
@[simp]
theorem length_omegaPerm (w : Equiv.Perm ℤ) : length (omegaPerm w) = length w := by
  rw [length_eq_natCard, length_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        ⟨(1 - j, 1 - i), ⟨by have := hij.1; omega, by
          have h2 : omegaPerm w j < omegaPerm w i := hij.2
          rw [omegaPerm_apply, omegaPerm_apply] at h2; change w (1 - i) < w (1 - j); omega⟩⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        ⟨(1 - b, 1 - a), ⟨by have := hab.1; omega, by
          change omegaPerm w (1 - a) < omegaPerm w (1 - b)
          rw [omegaPerm_apply, omegaPerm_apply]
          have ha : 1 - (1 - a) = a := by omega
          have hb : 1 - (1 - b) = b := by omega
          have h2 : w b < w a := hab.2
          rw [ha, hb]; omega⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega }

/-- For any $w \in \mathcal{S}_{\mathbb{Z}}$, $\ell(\omega(w)) = \ell(w)$. -/
theorem length_omega (w : symmZ) : length (omega w).val = length w.val := length_omegaPerm w.val

lemma isLengthAdditiveMul_omega {u v w : symmZ} (h : IsLengthAdditiveMul u v w) :
    IsLengthAdditiveMul (omega u) (omega v) (omega w) := by
  rw [isLengthAdditiveMul_iff] at h ⊢
  exact ⟨by rw [← map_mul, h.1], by simpa only [length_omega] using h.2⟩

/-- The automorphism $\omega$ of $\mathcal{S}_{\mathbb{Z}}$ is an outer automorphism. -/
theorem not_isInner_omega : ¬ ∃ g : symmZ, ∀ w : symmZ, omega w = g * w * g⁻¹ := by
  rintro ⟨⟨g, hg⟩, hconj⟩
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hg
  let m : ℤ := n + 1
  have hw := congr_arg (fun u : symmZ ↦ u.val m) (hconj (simpleReflection m))
  simp only [omega_apply, Subgroup.coe_mul, InvMemClass.coe_inv, Equiv.Perm.mul_apply,
    coe_simpleReflection] at hw
  have hgm : g⁻¹ m = m := inv_apply_eq_self_of_apply_eq_self g (hn m (by rw [Set.mem_Icc]; omega))
  have hgm1 : g (m + 1) = m + 1 := hn (m + 1) (by rw [Set.mem_Icc]; omega)
  rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hgm, Equiv.swap_apply_left, hgm1] at hw
  omega

/-- Shifted Bruhat rank identity for $\omega$:
$k_{\omega(w)}(p, q) = k_w(-p, -q) + (p - q)$ in $\mathbb{Z}$. -/
theorem natCast_bruhatRank_omega (w : symmZ) (p q : ℤ) :
    (bruhatRank (omega w).val p q : ℤ) = (bruhatRank w.val (-p) (-q) : ℤ) + (p - q) := by
  have hcard : bruhatRank (omega w).val p q = {b : ℤ | -p < b ∧ w.val b ≤ -q}.ncard := by
    rw [bruhatRank_eq_natCard, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨1 - a, ⟨by have := ha.1; omega, by
          have h2 : q < (omega w).val a := ha.2; rw [omega_apply] at h2; omega⟩⟩
        invFun := fun ⟨b, hb⟩ ↦ ⟨1 - b, ⟨by have := hb.1; omega, by
          change q < 1 - w.val (1 - (1 - b)); have h1 : 1 - (1 - b) = b := by omega
          have := hb.2; rw [h1]; omega⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega
        right_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega }
  have h := natCast_bruhatRank_eq_ncard_gt_le_add w.property (-p) (-q)
  rw [hcard]; omega

/-- On the diagonal, $k_{\omega(w)}(p, p) = k_w(-p, -p)$. -/
theorem bruhatRank_omega_diag (w : symmZ) (p : ℤ) :
    bruhatRank (omega w).val p p = bruhatRank w.val (-p) (-p) := by
  have h := natCast_bruhatRank_omega w p p; omega

/-- The outer involution $\omega$ is a Bruhat order automorphism of $\mathcal{S}_{\mathbb{Z}}$. -/
@[simp]
theorem omega_le_omega_iff {v w : symmZ} : omega v ≤ omega w ↔ v ≤ w := by
  simp only [le_iff_forall_bruhatRank_le]
  refine ⟨fun h p q ↦ ?_, fun h p q ↦ ?_⟩
  · have h1 := h (-p) (-q); have hv := natCast_bruhatRank_omega v (-p) (-q)
    have hw := natCast_bruhatRank_omega w (-p) (-q); simp only [neg_neg] at hv hw; omega
  · have h1 := h (-p) (-q); have hv := natCast_bruhatRank_omega v p q
    have hw := natCast_bruhatRank_omega w p q; omega

/-- Integer-shift conjugation on $\mathrm{Bij}(\mathbb{Z})$:
$\mathrm{shiftPerm}(m, w)(i) = m + w(i - m)$. -/
@[expose] def shiftPerm (m : ℤ) : Equiv.Perm ℤ ≃* Equiv.Perm ℤ where
  toFun w := Equiv.addLeft m * w * Equiv.addLeft (-m)
  invFun w := Equiv.addLeft (-m) * w * Equiv.addLeft m
  left_inv w := by
    ext i; simp only [Equiv.Perm.mul_apply, Equiv.coe_addLeft]
    have h : -m + (m + i) = i := by omega
    rw [h]; omega
  right_inv w := by
    ext i; simp only [Equiv.Perm.mul_apply, Equiv.coe_addLeft]
    have h : m + (-m + i) = i := by omega
    rw [h]; omega
  map_mul' u v := by
    ext i; simp only [Equiv.Perm.mul_apply, Equiv.coe_addLeft]
    have h : -m + (m + v (-m + i)) = v (-m + i) := by omega
    rw [h]

@[simp, grind =]
lemma shiftPerm_apply (m : ℤ) (w : Equiv.Perm ℤ) (i : ℤ) :
    shiftPerm m w i = m + w (i - m) := by
  change m + w (-m + i) = m + w (i - m)
  congr 2; omega

@[simp]
lemma shiftPerm_zero (w : Equiv.Perm ℤ) : shiftPerm 0 w = w := by
  ext i; simp

lemma shiftPerm_add (m n : ℤ) (w : Equiv.Perm ℤ) :
    shiftPerm (m + n) w = shiftPerm m (shiftPerm n w) := by
  ext i; simp only [shiftPerm_apply]
  have h : i - m - n = i - (m + n) := by omega
  rw [h]; omega

@[simp]
lemma shiftPerm_symm (m : ℤ) : (shiftPerm m).symm = shiftPerm (-m) := by
  ext w i
  change -m + w (m + i) = shiftPerm (-m) w i
  rw [shiftPerm_apply]
  congr 2; omega

lemma shiftPerm_mem_symmZ (m : ℤ) {w : Equiv.Perm ℤ} (hw : w ∈ symmZ) :
    shiftPerm m w ∈ symmZ :=
  (hw.image (fun i ↦ i + m)).subset fun i hi ↦ ⟨i - m,
    fun hfix ↦ hi (by rw [shiftPerm_apply, hfix]; omega), by dsimp; omega⟩

/-- The shift automorphism $\gamma^m : \mathcal{S}_{\mathbb{Z}} \simeq^* \mathcal{S}_{\mathbb{Z}}$
acting by $\gamma^m(w)(i) = m + w(i - m)$. -/
@[expose] def gammaPow (m : ℤ) : symmZ ≃* symmZ where
  toFun w := ⟨shiftPerm m w.val, shiftPerm_mem_symmZ m w.property⟩
  invFun w := ⟨shiftPerm (-m) w.val, shiftPerm_mem_symmZ (-m) w.property⟩
  left_inv w := by
    ext i; simp only [shiftPerm_apply]
    have h : i - -m - m = i := by omega
    rw [h]; omega
  right_inv w := by
    ext i; simp only [shiftPerm_apply]
    have h : i - m - -m = i := by omega
    rw [h]; omega
  map_mul' u v := Subtype.ext ((shiftPerm m).map_mul u.val v.val)

@[simp, grind =]
lemma gammaPow_coe (m : ℤ) (w : symmZ) : (gammaPow m w : Equiv.Perm ℤ) = shiftPerm m w.val := rfl

@[grind =]
lemma gammaPow_apply (m : ℤ) (w : symmZ) (i : ℤ) :
    (gammaPow m w : Equiv.Perm ℤ) i = m + w.val (i - m) := shiftPerm_apply m w.val i

@[simp]
lemma gammaPow_zero : gammaPow 0 = MulEquiv.refl symmZ := by
  ext w i; simp

lemma gammaPow_add (m n : ℤ) (w : symmZ) :
    gammaPow (m + n) w = gammaPow m (gammaPow n w) :=
  Subtype.ext (shiftPerm_add m n w.val)

@[simp]
lemma gammaPow_symm (m : ℤ) : (gammaPow m).symm = gammaPow (-m) := by
  ext w i; rfl

@[simp]
lemma gammaPow_simpleReflection (m k : ℤ) :
    gammaPow m (simpleReflection k) = simpleReflection (k + m) := by
  ext i; simp only [gammaPow_apply, coe_simpleReflection]
  by_cases h1 : i = k + m
  · subst h1; have h : k + m - m = k := by omega
    rw [h, Equiv.swap_apply_left, Equiv.swap_apply_left]; omega
  · by_cases h2 : i = k + m + 1
    · subst h2; have h : k + m + 1 - m = k + 1 := by omega
      rw [h, Equiv.swap_apply_right, Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne h1 h2]; omega

/-- Shifting by $m \in \mathbb{Z}$ preserves Coxeter length:
$\ell(\mathrm{shiftPerm}(m, w)) = \ell(w)$. -/
@[simp]
theorem length_shiftPerm (m : ℤ) (w : Equiv.Perm ℤ) : length (shiftPerm m w) = length w := by
  rw [length_eq_natCard, length_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        ⟨(i - m, j - m), ⟨by have := hij.1; omega, by
          have h2 : shiftPerm m w j < shiftPerm m w i := hij.2
          rw [shiftPerm_apply, shiftPerm_apply] at h2
          change w (j - m) < w (i - m); omega⟩⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        ⟨(a + m, b + m), ⟨by have := hab.1; omega, by
          change shiftPerm m w (b + m) < shiftPerm m w (a + m)
          rw [shiftPerm_apply, shiftPerm_apply]
          have ha : a + m - m = a := by omega
          have hb : b + m - m = b := by omega
          have h2 : w b < w a := hab.2
          rw [ha, hb]; omega⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> dsimp <;> omega }

/-- For any $w \in \mathcal{S}_{\mathbb{Z}}$, $\ell(\gamma^m(w)) = \ell(w)$. -/
theorem length_gammaPow (m : ℤ) (w : symmZ) : length (gammaPow m w).val = length w.val :=
  length_shiftPerm m w.val

/-- Shifted Bruhat rank invariance under `shiftPerm`:
$k_{\mathrm{shiftPerm}(m, w)}(p + m, q + m) = k_w(p, q)$. -/
@[simp]
theorem bruhatRank_shiftPerm (m : ℤ) (w : Equiv.Perm ℤ) (p q : ℤ) :
    bruhatRank (shiftPerm m w) (p + m) (q + m) = bruhatRank w p q := by
  rw [bruhatRank_eq_natCard, bruhatRank_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨a - m, ⟨by have := ha.1; omega, by
          have h2 : q + m < shiftPerm m w a := ha.2
          rw [shiftPerm_apply] at h2; omega⟩⟩
      invFun := fun ⟨b, hb⟩ ↦
        ⟨b + m, ⟨by have := hb.1; omega, by
          rw [shiftPerm_apply]
          have h : b + m - m = b := by omega
          have h2 : q < w b := hb.2
          rw [h]; omega⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega
      right_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega }

/-- Shifted Bruhat rank invariance under $\gamma^m$:
$k_{\gamma^m(w)}(p + m, q + m) = k_w(p, q)$. -/
theorem bruhatRank_gammaPow (m : ℤ) (w : symmZ) (p q : ℤ) :
    bruhatRank (gammaPow m w).val (p + m) (q + m) = bruhatRank w.val p q :=
  bruhatRank_shiftPerm m w.val p q

/-- The shift automorphism $\gamma^m$ is a Bruhat order automorphism of
$\mathcal{S}_{\mathbb{Z}}$. -/
@[simp]
theorem gammaPow_le_gammaPow_iff (m : ℤ) {v w : symmZ} :
    gammaPow m v ≤ gammaPow m w ↔ v ≤ w := by
  simp only [le_iff_forall_bruhatRank_le]
  refine ⟨fun h p q ↦ ?_, fun h p q ↦ ?_⟩
  · simpa only [bruhatRank_gammaPow] using h (p + m) (q + m)
  · have hp : p = (p - m) + m := by omega
    have hq : q = (q - m) + m := by omega
    rw [hp, hq, bruhatRank_gammaPow, bruhatRank_gammaPow]
    exact h (p - m) (q - m)

/-- Every $w \in \mathcal{S}_{\mathbb{Z}}$ shifts into $\mathcal{S}_+$ under $\gamma^m$ for some
$m \in \mathbb{N}$. -/
theorem exists_nat_gammaPow_mem_symmPos (w : symmZ) :
    ∃ m : ℕ, (gammaPow (m : ℤ) w).val ∈ symmPos :=
  exists_mem_symmPos_shift w

end OuterAndShiftAutomorphisms

section GrassmannianAndYoungDiagram

/-- A function $w : \mathbb{Z} \to \mathbb{Z}$ is **Grassmannian** if it has no descents except
possibly at $0$, i.e., $w(i) < w(i + 1)$ for all $i \neq 0$. -/
@[expose] def IsGrassmannian (w : ℤ → ℤ) : Prop := ∀ i : ℤ, i ≠ 0 → w i < w (i + 1)

@[grind =]
lemma isGrassmannian_iff {w : ℤ → ℤ} :
    IsGrassmannian w ↔ ∀ i : ℤ, i ≠ 0 → w i < w (i + 1) := Iff.rfl

lemma isGrassmannian_one : IsGrassmannian (1 : Equiv.Perm ℤ) := fun _ _ ↦ by simp

lemma isGrassmannian_simpleReflection_zero : IsGrassmannian (simpleReflection 0).val := by
  intro i hi
  by_cases hi1 : i = -1
  · subst hi1; decide
  · by_cases hi2 : i = 1
    · subst hi2; decide
    · rw [simpleReflection_apply_of_ne hi (by omega),
        simpleReflection_apply_of_ne (by omega) (by omega)]; omega

/-- There exists a non-identity Grassmannian permutation in $\mathcal{S}_{\mathbb{Z}}$. -/
lemma exists_ne_one_isGrassmannian : ∃ w : symmZ, w ≠ 1 ∧ IsGrassmannian w.val :=
  ⟨simpleReflection 0, simpleReflection_ne_one 0, isGrassmannian_simpleReflection_zero⟩

/-- There exists a permutation in $\mathcal{S}_{\mathbb{Z}}$ that is not Grassmannian. -/
lemma exists_not_isGrassmannian : ∃ w : symmZ, ¬ IsGrassmannian w.val :=
  ⟨simpleReflection 1, fun h ↦ by have h1 := h 1 (by decide); revert h1; decide⟩

lemma sub_le_sub_of_isGrassmannian_nonpos {w : ℤ → ℤ} (hw : IsGrassmannian w)
    {a b : ℤ} (hab : a ≤ b) (hb : b ≤ 0) : w a - a ≤ w b - b := by
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hw (a + k) (by omega); have hih := ih (by omega) (by omega)
    have heq : a + ↑(k + 1) = a + (k : ℤ) + 1 := by push_cast; omega
    rw [heq]; omega

lemma sub_le_sub_of_isGrassmannian_pos {w : ℤ → ℤ} (hw : IsGrassmannian w)
    {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) : w a - a ≤ w b - b := by
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hw (a + k) (by omega); have hih := ih (by omega)
    have heq : a + ↑(k + 1) = a + (k : ℤ) + 1 := by push_cast; omega
    rw [heq]; omega

lemma le_apply_of_isGrassmannian_of_nonpos {w : Equiv.Perm ℤ} (hwZ : w ∈ symmZ)
    (hw : IsGrassmannian w) {i : ℤ} (hi : i ≤ 0) : i ≤ w i := by
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hwZ
  have hle := sub_le_sub_of_isGrassmannian_nonpos hw (min_le_left i (-n - 1)) hi
  rw [hn (min i (-n - 1)) (by rw [Set.mem_Icc]; omega)] at hle; omega

lemma apply_le_of_isGrassmannian_of_pos {w : Equiv.Perm ℤ} (hwZ : w ∈ symmZ)
    (hw : IsGrassmannian w) {i : ℤ} (hi : 1 ≤ i) : w i ≤ i := by
  obtain ⟨n, _, hn⟩ := exists_pos_forall_apply_eq_self_of_mem_symmZ hwZ
  have hle := sub_le_sub_of_isGrassmannian_pos hw hi (le_max_left i (n + 1))
  rw [hn (max i (n + 1)) (by rw [Set.mem_Icc]; omega)] at hle; omega

/-- Two Grassmannian permutations agreeing on all non-positive integers are equal. -/
lemma eq_of_isGrassmannian_of_eq_on_nonpos {u v : Equiv.Perm ℤ}
    (hu : IsGrassmannian u) (hv : IsGrassmannian v) (hnonpos : ∀ k ≤ 0, u k = v k) : u = v := by
  suffices h : ∀ {w₁ w₂ : Equiv.Perm ℤ}, IsGrassmannian w₁ → IsGrassmannian w₂ →
      (∀ k ≤ 0, w₁ k = w₂ k) → ∀ m : ℕ, w₁ (m + 1) ≤ w₂ (m + 1) by
    ext k; rcases le_or_gt k 0 with hk | hk
    · exact hnonpos k hk
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      exact le_antisymm (h hu hv hnonpos m) (h hv hu (fun j hj ↦ (hnonpos j hj).symm) m)
  intro w₁ w₂ hw₁ hw₂ hnp m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨a, ha⟩ := w₁.surjective (w₂ (m + 1))
    rcases le_or_gt a 0 with ha0 | ha0
    · have haeq : a = (m : ℤ) + 1 := w₂.injective ((hnp a ha0).symm.trans ha); omega
    · rcases lt_trichotomy a ((m : ℤ) + 1) with hlt | rfl | hgt
      · obtain ⟨j, hj, rfl⟩ : ∃ j < m, a = (j : ℤ) + 1 := ⟨(a - 1).toNat, by omega, by omega⟩
        have := ih j hj
        have := sub_le_sub_of_isGrassmannian_pos hw₂ (a := (j : ℤ) + 1) (b := (m : ℤ) + 1)
          (by omega) (by omega)
        omega
      · omega
      · have := sub_le_sub_of_isGrassmannian_pos hw₁ (a := (m : ℤ) + 1) (b := a)
          (by omega) hgt.le
        omega

private lemma sortedGE_grassmannianRowLens (w : {w : symmZ // IsGrassmannian w.val}) (N : ℕ) :
    ((List.range N).map (fun i : ℕ ↦ (w.val.val (-(i : ℤ)) + (i : ℤ)).toNat)).SortedGE := by
  refine (List.pairwise_le_range.map (S := (· ≥ ·))
    (fun i : ℕ ↦ (w.val.val (-(i : ℤ)) + (i : ℤ)).toNat) fun i j hij ↦ ?_).sortedGE
  have hle := sub_le_sub_of_isGrassmannian_nonpos w.property
    (a := -(j : ℤ)) (b := -(i : ℤ)) (by omega) (by omega)
  omega

/-- The `YoungDiagram` associated directly to a Grassmannian permutation
$w \in \mathcal{S}_{\mathbb{Z}}$, with row lengths $\lambda_{i+1} = w(-i) + i$. -/
noncomputable def toYoungDiagram (w : {w : symmZ // IsGrassmannian w.val}) : YoungDiagram :=
  let N := Classical.choose (exists_pos_forall_apply_eq_self_of_mem_symmZ w.val.property)
  YoungDiagram.ofRowLens
    ((List.range (N + 1)).map (fun i : ℕ ↦ (w.val.val (-(i : ℤ)) + (i : ℤ)).toNat))
    (sortedGE_grassmannianRowLens w (N + 1))

/-- Row lengths of `toYoungDiagram w`: $(\mathrm{toYoungDiagram}\ w).\mathrm{rowLen}(i) =
w(-i) + i$. -/
@[simp, grind =]
lemma toYoungDiagram_rowLen (w : {w : symmZ // IsGrassmannian w.val}) (i : ℕ) :
    ((toYoungDiagram w).rowLen i : ℤ) = w.val.val (-(i : ℤ)) + (i : ℤ) := by
  let hspec := Classical.choose_spec (exists_pos_forall_apply_eq_self_of_mem_symmZ w.val.property)
  let N := Classical.choose (exists_pos_forall_apply_eq_self_of_mem_symmZ w.val.property)
  have hge : -(i : ℤ) ≤ w.val.val (-(i : ℤ)) :=
    le_apply_of_isGrassmannian_of_nonpos w.val.property w.property (by omega)
  by_cases hlt : i < N + 1
  · have hlen : i < ((List.range (N + 1)).map
        (fun j : ℕ ↦ (w.val.val (-(j : ℤ)) + (j : ℤ)).toNat)).length := by simp [hlt]
    have hrow := YoungDiagram.rowLen_ofRowLens ⟨i, hlen⟩
      (hw := sortedGE_grassmannianRowLens w (N + 1))
    have hrow' : (toYoungDiagram w).rowLen i = (w.val.val (-(i : ℤ)) + (i : ℤ)).toNat := by
      simpa [toYoungDiagram, N] using hrow
    rw [hrow']; omega
  · have hfix : w.val.val (-(i : ℤ)) = -(i : ℤ) := hspec.2 (-(i : ℤ)) (by rw [Set.mem_Icc]; omega)
    have hzero : (toYoungDiagram w).rowLen i = 0 := by
      by_contra hne
      have hmem : (i, 0) ∈ toYoungDiagram w :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      rw [toYoungDiagram, YoungDiagram.mem_ofRowLens] at hmem
      simp only [List.length_map, List.length_range] at hmem
      exact hlt hmem.1
    rw [hzero, hfix]; omega

private def ofYoungDiagramFun (lam : YoungDiagram) (k : ℤ) : ℤ :=
  if k ≤ 0 then (lam.rowLen (-k).toNat : ℤ) + k else k - (lam.colLen (k - 1).toNat : ℤ)

private lemma rowLen_sub_ne_add_one_sub_colLen (lam : YoungDiagram) (i j : ℕ) :
    (lam.rowLen i : ℤ) - i ≠ (j : ℤ) + 1 - (lam.colLen j : ℤ) := by
  by_cases hmem : (i, j) ∈ lam
  · have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
  · have := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hmem)
    have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hmem); omega

private lemma isGrassmannian_ofYoungDiagramFun (lam : YoungDiagram) :
    IsGrassmannian (ofYoungDiagramFun lam) := by
  intro i hi
  rcases lt_trichotomy i 0 with hlt | rfl | hgt
  · have hi0 : i ≤ 0 := hlt.le; have hi1 : i + 1 ≤ 0 := by omega
    simp only [ofYoungDiagramFun, hi0, hi1, ↓reduceIte]
    have := lam.rowLen_anti (-(i + 1)).toNat (-i).toNat (by omega); omega
  · exact (hi rfl).elim
  · have hi0 : ¬ i ≤ 0 := by omega
    have hi1 : ¬ i + 1 ≤ 0 := by omega
    simp only [ofYoungDiagramFun, hi0, hi1, ↓reduceIte]
    have := lam.colLen_anti (i - 1).toNat (i + 1 - 1).toNat (by omega); omega

private lemma injective_ofYoungDiagramFun (lam : YoungDiagram) :
    Function.Injective (ofYoungDiagramFun lam) := by
  intro a b hab
  have hgr := isGrassmannian_ofYoungDiagramFun lam
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := sub_le_sub_of_isGrassmannian_nonpos hgr hlt.le hb; omega
    · rfl
    · have := sub_le_sub_of_isGrassmannian_nonpos hgr hgt.le ha; omega
  · have hnb : ¬ b ≤ 0 := not_le.mpr hb; simp only [ofYoungDiagramFun, ha, hnb, ↓reduceIte] at hab
    exact (rowLen_sub_ne_add_one_sub_colLen lam (-a).toNat (b - 1).toNat (by omega)).elim
  · have hna : ¬ a ≤ 0 := not_le.mpr ha; simp only [ofYoungDiagramFun, hna, hb, ↓reduceIte] at hab
    exact (rowLen_sub_ne_add_one_sub_colLen lam (-b).toNat (a - 1).toNat (by omega)).elim
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := sub_le_sub_of_isGrassmannian_pos hgr ha hlt.le; omega
    · rfl
    · have := sub_le_sub_of_isGrassmannian_pos hgr hb hgt.le; omega

private lemma ofYoungDiagramFun_eq_self_of_notMem_Icc (lam : YoungDiagram) {k : ℤ}
    (hk : k ∉ Set.Icc (-(lam.colLen 0 : ℤ)) (lam.rowLen 0 : ℤ)) :
    ofYoungDiagramFun lam k = k := by
  rw [Set.mem_Icc, not_and_or] at hk
  rcases le_or_gt k 0 with hk0 | hk0
  · simp only [ofYoungDiagramFun, hk0, ↓reduceIte]
    have hnot : ((-k).toNat, 0) ∉ lam := mt YoungDiagram.mem_iff_lt_colLen.mp (by omega)
    have hrow : lam.rowLen (-k).toNat = 0 :=
      Nat.eq_zero_of_not_pos (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot)
    omega
  · have hnk : ¬ k ≤ 0 := not_le.mpr hk0; simp only [ofYoungDiagramFun, hnk, ↓reduceIte]
    have hnot : (0, (k - 1).toNat) ∉ lam := mt YoungDiagram.mem_iff_lt_rowLen.mp (by omega)
    have hcol : lam.colLen (k - 1).toNat = 0 :=
      Nat.eq_zero_of_not_pos (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot)
    omega

private lemma bijective_ofYoungDiagramFun (lam : YoungDiagram) :
    Function.Bijective (ofYoungDiagramFun lam) := by
  refine ⟨injective_ofYoungDiagramFun lam, fun y ↦ ?_⟩
  let s := Finset.Icc (-(lam.colLen 0 : ℤ)) (lam.rowLen 0 : ℤ)
  by_cases hy : y ∈ Set.Icc (-(lam.colLen 0 : ℤ)) (lam.rowLen 0 : ℤ)
  · obtain ⟨x, _, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le
      (fun x (_ : x ∈ s) ↦ ofYoungDiagramFun lam x)
      (fun x hx ↦ by
        rw [Finset.mem_Icc] at hx ⊢
        rcases le_or_gt x 0 with hx0 | hx0
        · simp only [ofYoungDiagramFun, hx0, ↓reduceIte]
          have := lam.rowLen_anti 0 (-x).toNat (Nat.zero_le _); omega
        · have hnx : ¬ x ≤ 0 := not_le.mpr hx0; simp only [ofYoungDiagramFun, hnx, ↓reduceIte]
          have := lam.colLen_anti 0 (x - 1).toNat (Nat.zero_le _); omega)
      (fun _ _ _ _ h ↦ injective_ofYoungDiagramFun lam h) le_rfl y (Finset.mem_Icc.mpr hy)
    exact ⟨x, rfl⟩
  · exact ⟨y, ofYoungDiagramFun_eq_self_of_notMem_Icc lam hy⟩

/-- The Grassmannian permutation $w_\lambda \in \mathcal{S}_{\mathbb{Z}}$ associated directly to
a `YoungDiagram` $\lambda$: $w_\lambda(k) = \lambda.\mathrm{rowLen}(-k) + k$ for $k \le 0$ and
$w_\lambda(k) = k - \lambda.\mathrm{colLen}(k - 1)$ for $k > 0$. -/
noncomputable def ofYoungDiagram (lam : YoungDiagram) : symmZ :=
  ⟨Equiv.ofBijective (ofYoungDiagramFun lam) (bijective_ofYoungDiagramFun lam),
    mem_symmZ_iff_exists_Icc.mpr ⟨-(lam.colLen 0 : ℤ), (lam.rowLen 0 : ℤ),
      fun _ hk ↦ ofYoungDiagramFun_eq_self_of_notMem_Icc lam hk⟩⟩

lemma isGrassmannian_ofYoungDiagram (lam : YoungDiagram) :
    IsGrassmannian (ofYoungDiagram lam).val := isGrassmannian_ofYoungDiagramFun lam

/-- Formula for `ofYoungDiagram lam` on non-positive integers $k \le 0$. -/
@[simp, grind =]
theorem ofYoungDiagram_apply_nonpos (lam : YoungDiagram) {k : ℤ} (hk : k ≤ 0) :
    (ofYoungDiagram lam).val k = (lam.rowLen (-k).toNat : ℤ) + k := by
  change ofYoungDiagramFun lam k = _; simp [ofYoungDiagramFun, hk]

/-- Formula for `ofYoungDiagram lam` on positive integers $k > 0$. -/
@[simp, grind =]
theorem ofYoungDiagram_apply_pos (lam : YoungDiagram) {k : ℤ} (hk : 0 < k) :
    (ofYoungDiagram lam).val k = k - (lam.colLen (k - 1).toNat : ℤ) := by
  change ofYoungDiagramFun lam k = _; have hnk : ¬ k ≤ 0 := not_le.mpr hk
  simp [ofYoungDiagramFun, hnk]

lemma strictMono_ofYoungDiagram_pos (lam : YoungDiagram) :
    StrictMono (fun k : {k : ℤ // 0 < k} ↦ (ofYoungDiagram lam).val k.val) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab
  have := sub_le_sub_of_isGrassmannian_pos (isGrassmannian_ofYoungDiagram lam)
    (a := a) (b := b) (by omega) hab.le
  change (ofYoungDiagram lam).val a < (ofYoungDiagram lam).val b; omega

@[simp]
lemma ofYoungDiagram_bot : ofYoungDiagram ⊥ = 1 := by
  ext k; rcases le_or_gt k 0 with hk | hk
  · rw [ofYoungDiagram_apply_nonpos ⊥ hk]
    have hrow : (⊥ : YoungDiagram).rowLen (-k).toNat = 0 :=
      Nat.eq_zero_of_not_pos (mt YoungDiagram.mem_iff_lt_rowLen.mpr (YoungDiagram.notMem_bot _))
    rw [hrow]; simp
  · rw [ofYoungDiagram_apply_pos ⊥ hk]
    have hcol : (⊥ : YoungDiagram).colLen (k - 1).toNat = 0 :=
      Nat.eq_zero_of_not_pos (mt YoungDiagram.mem_iff_lt_colLen.mpr (YoungDiagram.notMem_bot _))
    rw [hcol]; simp

/-- The canonical bijection between Grassmannian permutations in $\mathcal{S}_{\mathbb{Z}}$ and
Mathlib's `YoungDiagram`. -/
noncomputable def grassmannianEquivYoungDiagram :
    {w : symmZ // IsGrassmannian w.val} ≃ YoungDiagram where
  toFun := toYoungDiagram
  invFun lam := ⟨ofYoungDiagram lam, isGrassmannian_ofYoungDiagram lam⟩
  left_inv w := by
    ext k
    refine congr_fun (congr_arg DFunLike.coe <|
      eq_of_isGrassmannian_of_eq_on_nonpos
        (isGrassmannian_ofYoungDiagram (toYoungDiagram w)) w.property fun j hj ↦ ?_) k
    rw [ofYoungDiagram_apply_nonpos _ hj, toYoungDiagram_rowLen]
    have hidx : -((-j).toNat : ℤ) = j := by omega
    rw [hidx]; omega
  right_inv lam := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    have h := toYoungDiagram_rowLen ⟨ofYoungDiagram lam, isGrassmannian_ofYoungDiagram lam⟩ i
    rw [ofYoungDiagram_apply_nonpos lam (by omega)] at h
    have hidx : (- -(i : ℤ)).toNat = i := by omega
    rw [hidx] at h; omega

@[simp, grind =]
lemma grassmannianEquivYoungDiagram_apply (w : {w : symmZ // IsGrassmannian w.val}) :
    grassmannianEquivYoungDiagram w = toYoungDiagram w := by rfl

@[simp, grind =]
lemma grassmannianEquivYoungDiagram_symm_coe (lam : YoungDiagram) :
    (grassmannianEquivYoungDiagram.symm lam).val = ofYoungDiagram lam := by rfl

/-- The outer involution $\omega$ sends $w_\lambda$ to $w_{\lambda^{\mathsf{T}}}$. -/
@[simp]
theorem omega_ofYoungDiagram (lam : YoungDiagram) :
    omega (ofYoungDiagram lam) = ofYoungDiagram lam.transpose := by
  ext k; rw [omega_apply]
  rcases le_or_gt k 0 with hk | hk
  · rw [ofYoungDiagram_apply_pos lam (by omega), ofYoungDiagram_apply_nonpos lam.transpose hk,
      YoungDiagram.rowLen_transpose]
    have hidx : (1 - k - 1).toNat = (-k).toNat := by omega
    rw [hidx]; omega
  · rw [ofYoungDiagram_apply_nonpos lam (by omega), ofYoungDiagram_apply_pos lam.transpose hk,
      YoungDiagram.colLen_transpose]
    have hidx : (-(1 - k)).toNat = (k - 1).toNat := by omega
    rw [hidx]; omega

/-- For any Young diagram $\lambda$ and $k \ge 1$, the Bruhat rank of $w_\lambda$ at
$(0, \lambda_k - k)$ equals $k$. -/
theorem bruhatRank_ofYoungDiagram_zero (lam : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    bruhatRank (ofYoungDiagram lam).val 0 ((lam.rowLen (k - 1) : ℤ) - k) = k := by
  have hset : bruhatRankSet (ofYoungDiagram lam).val 0 ((lam.rowLen (k - 1) : ℤ) - k) =
      Set.Icc (1 - (k : ℤ)) 0 := by
    ext a; simp only [mem_bruhatRankSet_iff, Set.mem_Icc]
    refine ⟨fun ⟨ha0, hgt⟩ ↦ ⟨by_contra fun hlt ↦ ?_, ha0⟩, fun ⟨hak, ha0⟩ ↦ ⟨ha0, ?_⟩⟩
    · rw [ofYoungDiagram_apply_nonpos lam ha0] at hgt
      have := lam.rowLen_anti (k - 1) (-a).toNat (by omega); omega
    · rw [ofYoungDiagram_apply_nonpos lam ha0]
      have := lam.rowLen_anti (-a).toNat (k - 1) (by omega); omega
  rw [bruhatRank_def, hset, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]; omega

private lemma bruhatRank_ofYoungDiagram_le_of_nonpos {lam mu : YoungDiagram} (h : lam ≤ mu)
    {p : ℤ} (hp : p ≤ 0) (q : ℤ) :
    bruhatRank (ofYoungDiagram lam).val p q ≤ bruhatRank (ofYoungDiagram mu).val p q := by
  rw [bruhatRank_def, bruhatRank_def]
  refine Set.ncard_le_ncard (fun a ⟨hap, hqa⟩ ↦ ⟨hap, ?_⟩)
    (finite_bruhatRankSet (ofYoungDiagram mu).property p q)
  have ha0 : a ≤ 0 := hap.trans hp
  rw [ofYoungDiagram_apply_nonpos lam ha0] at hqa; rw [ofYoungDiagram_apply_nonpos mu ha0]
  have hrow : lam.rowLen (-a).toNat ≤ mu.rowLen (-a).toNat := by_contra fun hgt ↦
    lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hgt))))
  omega

/-- The correspondence $\lambda \mapsto w_\lambda$ is an order embedding from Young diagrams
ordered by containment into $\mathcal{S}_{\mathbb{Z}}$ with Bruhat order:
$w_\lambda \le w_\mu \iff \lambda \le \mu$. -/
theorem ofYoungDiagram_le_ofYoungDiagram_iff {lam mu : YoungDiagram} :
    ofYoungDiagram lam ≤ ofYoungDiagram mu ↔ lam ≤ mu := by
  refine ⟨fun h ⟨i, j⟩ hij ↦ ?_, fun h p q ↦ ?_⟩
  · have hj : j < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have hle : i + 1 ≤ bruhatRank (ofYoungDiagram mu).val 0 ((lam.rowLen i : ℤ) - (i + 1 : ℕ)) := by
      have hk := h 0 ((lam.rowLen i : ℤ) - (i + 1 : ℕ))
      have hlam := bruhatRank_ofYoungDiagram_zero lam (k := i + 1) (Nat.succ_pos i)
      simp only [Nat.add_sub_cancel] at hlam
      omega
    have hrow : lam.rowLen i ≤ mu.rowLen i := by_contra fun hlt ↦ by
      have hsub : bruhatRankSet (ofYoungDiagram mu).val 0 ((lam.rowLen i : ℤ) - (i + 1 : ℕ)) ⊆
          (Finset.Ioc (-(i : ℤ)) 0 : Set ℤ) := fun a ⟨ha0, hgt⟩ ↦ by
        rw [Finset.mem_coe, Finset.mem_Ioc]
        refine ⟨by_contra fun hale ↦ ?_, ha0⟩
        rw [ofYoungDiagram_apply_nonpos mu ha0] at hgt
        have := mu.rowLen_anti i (-a).toNat (by omega); omega
      have hcard : bruhatRank (ofYoungDiagram mu).val 0 ((lam.rowLen i : ℤ) - (i + 1 : ℕ)) ≤ i := by
        rw [bruhatRank_def]
        calc (bruhatRankSet (ofYoungDiagram mu).val 0 _).ncard
            ≤ (Finset.Ioc (-(i : ℤ)) 0 : Set ℤ).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = i := by rw [Set.ncard_coe_finset, Int.card_Ioc]; omega
      omega
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hj hrow)
  · rcases le_or_gt p 0 with hp | hp
    · exact bruhatRank_ofYoungDiagram_le_of_nonpos h hp q
    · have hneg := bruhatRank_ofYoungDiagram_le_of_nonpos (YoungDiagram.transpose_mono h)
        (p := -p) (by omega) (-q)
      rw [← omega_ofYoungDiagram, ← omega_ofYoungDiagram] at hneg
      have hlam := natCast_bruhatRank_omega (ofYoungDiagram lam) (-p) (-q)
      have hmu := natCast_bruhatRank_omega (ofYoungDiagram mu) (-p) (-q)
      simp only [neg_neg] at hlam hmu; omega

end GrassmannianAndYoungDiagram

end PaperLib.Combinatorics.IntPerm
