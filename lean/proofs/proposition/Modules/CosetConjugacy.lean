import Mathlib

namespace CosetConjugacy

variable {A : Type*} {B : Type*}

def fiber (f : A → Equiv.Perm B) : Equiv.Perm (A × B) where
  toFun x := (x.1, f x.1 x.2)
  invFun x := (x.1, (f x.1)⁻¹ x.2)
  left_inv x := by simp
  right_inv x := by simp

def shift [AddGroup A] (s : A) : Equiv.Perm (A × B) :=
  Equiv.prodCongr (Equiv.addRight s) (Equiv.refl B)

@[simp] theorem fiber_apply (f : A → Equiv.Perm B) (j : A) (x : B) :
    fiber f (j, x) = (j, f j x) := rfl

@[simp] theorem shift_apply [AddGroup A] (s j : A) (x : B) :
    shift s (j, x) = (j+s, x) := rfl

@[simp] theorem inverse_shift_apply [AddGroup A] (s j : A) (x : B) :
    (shift s : Equiv.Perm (A × B))⁻¹ (j,x) = (j-s,x) := by
  change (j + -s, x) = _
  rw [sub_eq_add_neg]

theorem shifted_fiber [AddGroup A] (s : A) (f : A → Equiv.Perm B) :
    shift s * fiber f * (shift s)⁻¹ = fiber (fun j => f (j-s)) := by
  apply Equiv.ext
  rintro ⟨j,x⟩
  simp [Equiv.Perm.mul_apply]

theorem fiber_commute (f g : A → Equiv.Perm B) (h : ∀ j, Commute (f j) (g j)) :
    Commute (fiber f) (fiber g) := by
  change fiber f * fiber g = fiber g * fiber f
  apply Equiv.ext
  rintro ⟨j,x⟩
  have h' := congrArg (fun u : Equiv.Perm B => u x) (h j).eq
  simpa [Equiv.Perm.mul_apply] using h'

theorem shift_pow [AddCommGroup A] (s : A) (m : ℕ) :
    (shift s : Equiv.Perm (A × B)) ^ m = shift (m • s) := by
  induction m with
  | zero =>
    apply Equiv.ext
    rintro ⟨j,x⟩
    simp [shift]
  | succ m ih =>
    rw [pow_succ, ih]
    apply Equiv.ext
    rintro ⟨j,x⟩
    simp [Equiv.Perm.mul_apply, succ_nsmul, add_comm, add_left_comm, add_assoc]

abbrev Modulus (d : ℕ) := 2^(d+2)
abbrev Index (d : ℕ) := ZMod (Modulus d)
abbrev FiberPoint (d : ℕ) := Index d × Fin 3

def distance (d : ℕ) : Index d := ((2^d : ℕ) : Index d)

def innerShift (d : ℕ) : Equiv.Perm (FiberPoint d) := shift 1

def flip (d : ℕ) (j : Index d) : Equiv.Perm (Fin 3) :=
  if j = 0 then Equiv.swap 0 1 else if j = distance d then Equiv.swap 1 2 else 1

def innerLamp (d : ℕ) : Equiv.Perm (FiberPoint d) := fiber (flip d)

private theorem modulus_eq (d : ℕ) : Modulus d = 4 * 2^d := by
  unfold Modulus
  rw [pow_add]
  omega

private theorem residue_injection (d : ℕ) {j k : ℕ}
    (hj : j < Modulus d) (hk : k < Modulus d)
    (h : (j : Index d) = (k : Index d)) : j = k := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at hv

private theorem distance_ne_zero (d : ℕ) : distance d ≠ 0 := by
  intro h
  have hp : 0 < 2^d := by positivity
  have he := residue_injection d (j := 2^d) (k := 0) (by rw [modulus_eq]; omega)
    (by positivity) (by simpa only [distance, Nat.cast_zero] using h)
  omega

private theorem neg_distance (d : ℕ) : -distance d = ((3 * 2^d : ℕ) : Index d) := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [distance, ← Nat.cast_add]
  have h : 2^d + 3 * 2^d = Modulus d := by rw [modulus_eq]; omega
  rw [h, ZMod.natCast_self]

private theorem distance_separation {d e : ℕ} (hne : e ≠ d) :
    let v : Index d := ((2^e : ℕ) : Index d)
    v ≠ distance d ∧ v ≠ -distance d := by
  dsimp only
  have hdpos : 0 < 2^d := by positivity
  have hdlt : 2^d < Modulus d := by rw [modulus_eq]; omega
  have hndlt : 3 * 2^d < Modulus d := by rw [modulus_eq]; omega
  rw [neg_distance, distance]
  by_cases hbig : d+2 ≤ e
  · have hcast : ((2^e : ℕ) : Index d) = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbig
      rw [hk, pow_add, Nat.cast_mul]
      change (Modulus d : Index d) * _ = 0
      rw [ZMod.natCast_self, zero_mul]
    rw [hcast]
    constructor
    · intro h
      exact (distance_ne_zero d) h.symm
    · intro h
      have he := residue_injection d (j := 0) (k := 3*2^d) (by positivity) hndlt (by simpa only [Nat.cast_zero] using h)
      omega
  · have hchoices : e < d ∨ e = d+1 := by omega
    rcases hchoices with hl | rfl
    · have he : 2^e < 2^d := Nat.pow_lt_pow_right (by decide) hl
      exact ⟨fun h => (ne_of_lt he) (residue_injection d (he.trans hdlt) hdlt h),
        fun h => (by omega : 2^e ≠ 3 * 2^d)
          (residue_injection d (he.trans hdlt) hndlt h)⟩
    · rw [pow_succ]
      have hp : 2^d * 2 < Modulus d := by rw [modulus_eq]; omega
      exact ⟨fun h => (by omega : 2^d * 2 ≠ 2^d) (residue_injection d hp hdlt h),
        fun h => (by omega : 2^d * 2 ≠ 3 * 2^d) (residue_injection d hp hndlt h)⟩

theorem inner_commute (d e : ℕ) :
    Commute (innerLamp d) ((innerShift d) ^ (2^e) * innerLamp d * ((innerShift d) ^ (2^e))⁻¹)
      ↔ e ≠ d := by
  rw [innerShift, shift_pow, nsmul_one, innerLamp, shifted_fiber]
  constructor
  · intro h he
    subst e
    have hn := distance_ne_zero d
    change Commute (fiber (flip d)) (fiber fun j => flip d (j - distance d)) at h
    have hz := congrArg (fun p : Equiv.Perm (FiberPoint d) => p (distance d, (0 : Fin 3))) h.eq
    simp only [Equiv.Perm.mul_apply, fiber_apply, sub_self, Prod.mk.injEq, true_and,
      flip, hn, ite_false, ite_true] at hz
    exact (by decide : Equiv.swap (1 : Fin 3) 2 (Equiv.swap 0 1 0) ≠
      Equiv.swap 0 1 (Equiv.swap 1 2 0)) hz
  · intro h
    have hs := distance_separation h
    let s : Index d := ((2^e : ℕ) : Index d)
    change s ≠ distance d ∧ s ≠ -distance d at hs
    change Commute (fiber (flip d)) (fiber (fun j => flip d (j-s)))
    apply fiber_commute
    intro j
    by_cases h0 : s = 0
    · simp [h0]
    · by_cases hj0 : j = 0
      · subst j
        have hne : -s ≠ distance d := fun h => hs.2 (neg_eq_iff_eq_neg.mp h)
        simp [flip, h0, hne]
      · by_cases hjr : j = distance d
        · subst j
          have hc : distance d - s ≠ 0 := fun h => hs.1 (sub_eq_zero.mp h).symm
          have hd : distance d - s ≠ distance d := fun h => h0 (sub_eq_self.mp h)
          simp [flip, hc, hd]
        · simp [flip, hj0, hjr]


def fiberHom : (A → Equiv.Perm B) →* Equiv.Perm (A × B) where
  toFun := fiber
  map_one' := by
    apply Equiv.ext
    rintro ⟨j,x⟩
    rfl
  map_mul' f g := by
    apply Equiv.ext
    rintro ⟨j,x⟩
    rfl

theorem fiberHom_injective : Function.Injective (fiberHom (A := A) (B := B)) := by
  intro f g h
  funext j
  apply Equiv.ext
  intro x
  exact congrArg (fun w : Equiv.Perm (A × B) => (w (j,x)).2) h

abbrev WitnessPoint (d : ℕ) := ZMod 3 × FiberPoint d

def outerOffset (d : ℕ) (j : ZMod 3) : Equiv.Perm (FiberPoint d) :=
  if j = 0 then innerLamp d else if j = 1 then innerShift d else 1

def outerX (d : ℕ) : Equiv.Perm (WitnessPoint d) := shift 1

def outerY (d : ℕ) : Equiv.Perm (WitnessPoint d) := fiberHom (outerOffset d)

theorem outer_coset_one (d : ℕ) :
    (outerX d)⁻¹ * outerY d * outerX d = fiberHom (fun j => outerOffset d (j+1)) := by
  change (shift (1 : ZMod 3))⁻¹ * fiber (outerOffset d) * shift 1 = _
  rw [show (shift (1 : ZMod 3) : Equiv.Perm (WitnessPoint d))⁻¹ = shift (-1) from ?_]
  · have h : (shift (-1 : ZMod 3) : Equiv.Perm (WitnessPoint d))⁻¹ = shift 1 := by
      apply Equiv.ext
      rintro ⟨j,x⟩
      simp
    rw [← h, shifted_fiber]
    change fiber (fun j => outerOffset d (j - -1)) = _
    simp only [sub_neg_eq_add]
    rfl
  · apply Equiv.ext
    rintro ⟨j,x⟩
    simp [sub_eq_add_neg]

theorem outer_commute (d e : ℕ) :
    let a := outerY d
    let b := (outerX d)⁻¹ * outerY d * outerX d
    Commute a (b ^ (2^e) * a * (b ^ (2^e))⁻¹) ↔ e ≠ d := by
  let f := outerOffset d
  let g : ZMod 3 → Equiv.Perm (FiberPoint d) := fun j => outerOffset d (j+1)
  dsimp only
  rw [outer_coset_one, outerY]
  change Commute (fiberHom f)
    (fiberHom g ^ (2^e) * fiberHom f * (fiberHom g ^ (2^e))⁻¹) ↔ e ≠ d
  simp only [← map_pow, ← map_inv, ← map_mul]
  let h := g ^ (2^e) * f * (g ^ (2^e))⁻¹
  change Commute (fiberHom f) (fiberHom h) ↔ _
  have hcomm : Commute (fiberHom f) (fiberHom h) ↔ ∀ j, Commute (f j) (h j) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, fiberHom_injective.eq_iff]
    exact ⟨fun he j => congrFun he j, fun he => funext he⟩
  rw [hcomm]
  have hc0 : f 0 = innerLamp d ∧ g 0 = innerShift d := by
    simp [f, g, outerOffset]
  have hc1 : g 1 = 1 := by
    change outerOffset d (1+1) = 1
    simp [outerOffset, show (1 : ZMod 3) + 1 ≠ 0 by decide,
      show (1 : ZMod 3) + 1 ≠ 1 by decide]
  have hc2 : f 2 = 1 := by
    change outerOffset d 2 = 1
    simp [outerOffset, show (2 : ZMod 3) ≠ 0 by decide,
      show (2 : ZMod 3) ≠ 1 by decide]
  have work0 : Commute (f 0) (h 0) ↔ e ≠ d := by
    change Commute (f 0) ((g 0) ^ (2^e) * f 0 * ((g 0) ^ (2^e))⁻¹) ↔ _
    rw [hc0.1, hc0.2, inner_commute]
  constructor
  · exact fun hh => work0.mp (hh 0)
  · intro he j
    have cases : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases j with rfl | rfl | rfl
    · exact work0.mpr he
    · change Commute (f 1) ((g 1) ^ (2^e) * f 1 * ((g 1) ^ (2^e))⁻¹)
      simp [hc1]
    · rw [hc2]
      exact Commute.one_left _

end CosetConjugacy

namespace CosetConjugacy

abbrev Base := FreeGroup (Fin 1)
abbrev Words := FreeGroup (Option (Fin 1))
abbrev Cyclic := Multiplicative (ZMod 3)

def baseGen : Base := FreeGroup.of 0

def modThree : Base →* Cyclic :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

def H : Subgroup Base := modThree.ker

def transversal (i : Fin 3) : Base := baseGen ^ i.val

theorem modThree_transversal (i : Fin 3) :
    modThree (transversal i) = Multiplicative.ofAdd (i.val : ZMod 3) := by
  simp [modThree, transversal, baseGen]
  change Multiplicative.ofAdd (i.val • (1 : ZMod 3)) = _
  simp

theorem modThree_surjective : Function.Surjective modThree := by
  intro z
  let i : Fin 3 := ⟨(Multiplicative.toAdd z).val, ZMod.val_lt _⟩
  use transversal i
  rw [modThree_transversal]
  change Multiplicative.ofAdd (((Multiplicative.toAdd z).val : ℕ) : ZMod 3) = z
  rw [ZMod.natCast_zmod_val]
  rfl

theorem transverses (g : Base) : ∃! i : Fin 3, g * (transversal i)⁻¹ ∈ H := by
  have test (i : Fin 3) : g * (transversal i)⁻¹ ∈ H ↔
      modThree g = Multiplicative.ofAdd (i.val : ZMod 3) := by
    change g * (transversal i)⁻¹ ∈ modThree.ker ↔ _
    rw [MonoidHom.mem_ker, map_mul, map_inv, modThree_transversal, mul_inv_eq_one]
  let i : Fin 3 := ⟨(Multiplicative.toAdd (modThree g)).val, ZMod.val_lt _⟩
  have hi : modThree g = Multiplicative.ofAdd (i.val : ZMod 3) :=
    (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _)).symm
  refine ⟨i, (test i).mpr hi, fun j hj => ?_⟩
  have he := congrArg (fun z : Cyclic => (Multiplicative.toAdd z).val)
    (((test j).mp hj).symm.trans hi)
  apply Fin.ext
  change (j.val : ZMod 3).val = (i.val : ZMod 3).val at he
  simpa only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt i.isLt] using he

theorem H_index : H.index = 3 := by
  unfold H
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr modThree_surjective, Subgroup.card_top]
  change Nat.card (ZMod 3) = 3
  simp

def includeBase : Base →* Words := FreeGroup.lift (fun i => FreeGroup.of (some i))

def stable : Words := FreeGroup.of none

def includeCosets : FreeGroup (Fin 3) →* Words :=
  FreeGroup.lift (fun i => (includeBase (transversal i))⁻¹ * stable * includeBase (transversal i))

def relWord {G : Type*} [Group G] (a b : G) (e : ℕ) : G :=
  let c := b^(2^e) * a * (b^(2^e))⁻¹
  a * c * a⁻¹ * c⁻¹

theorem relWord_eq_one {G : Type*} [Group G] (a b : G) (e : ℕ) :
    relWord a b e = 1 ↔ Commute a (b^(2^e) * a * (b^(2^e))⁻¹) := by
  unfold relWord Commute SemiconjBy
  dsimp only
  rw [mul_assoc (a * (b ^ (2^e) * a * (b ^ (2^e))⁻¹)), ← mul_inv_rev, mul_inv_eq_one]

def relators (S : Set ℕ) : Set (FreeGroup (Fin 3)) :=
  {w | ∃ e ∈ S, w = relWord (FreeGroup.of 0) (FreeGroup.of 1) e}

def baseRelators : Set Words :=
  {w | ∃ h : H, w = stable * includeBase (h : Base) * stable⁻¹ * (includeBase (h : Base))⁻¹}

abbrev N (S : Set ℕ) : Subgroup Words :=
  Subgroup.normalClosure (baseRelators ∪ (includeCosets '' relators S))

def action (d : ℕ) : Words →* Equiv.Perm (WitnessPoint d) :=
  FreeGroup.lift (fun opt => opt.elim (outerY d) (fun _ => outerX d))

def shifts (d : ℕ) : Cyclic →* Equiv.Perm (WitnessPoint d) where
  toFun z := shift (Multiplicative.toAdd z)
  map_one' := by
    apply Equiv.ext
    rintro ⟨j,p⟩
    simp
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨j,p⟩
    simp [Equiv.Perm.mul_apply, add_comm, add_left_comm]

theorem action_base (d : ℕ) :
    (action d).comp includeBase = (shifts d).comp modThree := by
  apply FreeGroup.ext_hom
  intro i
  simp [action, includeBase, shifts, modThree, outerX]

theorem action_coset_zero (d : ℕ) :
    action d (includeCosets (FreeGroup.of 0)) = outerY d := by
  simp [includeCosets, transversal, stable, action]

theorem action_coset_one (d : ℕ) :
    action d (includeCosets (FreeGroup.of 1)) = (outerX d)⁻¹ * outerY d * outerX d := by
  simp [includeCosets, transversal, baseGen, includeBase, stable, action]

theorem eval_relWord {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (a b : G) (e : ℕ) :
    f (relWord a b e) = relWord (f a) (f b) e := by
  simp [relWord]

theorem action_relWord (d e : ℕ) :
    action d (includeCosets (relWord (FreeGroup.of 0) (FreeGroup.of 1) e)) = 1 ↔
      e ≠ d := by
  rw [eval_relWord, eval_relWord, action_coset_zero, action_coset_one, relWord_eq_one]
  exact outer_commute d e

theorem detect (S : Set ℕ) (e : ℕ) :
    includeCosets (relWord (FreeGroup.of 0) (FreeGroup.of 1) e) ∈ N S ↔ e ∈ S := by
  constructor
  · intro he
    by_contra hne
    have hsub : N S ≤ (action e).ker := by
      apply Subgroup.normalClosure_le_normal
      intro w hw
      apply MonoidHom.mem_ker.mpr
      rcases hw with ⟨h, rfl⟩ | ⟨w, ⟨i, hi, rfl⟩, rfl⟩
      · have hz := congrArg (fun f : Base →* Equiv.Perm (WitnessPoint e) => f (h : Base)) (action_base e)
        change action e (includeBase (h : Base)) = shifts e (modThree (h : Base)) at hz
        have hh := MonoidHom.mem_ker.mp (h.property : (h : Base) ∈ modThree.ker)
        rw [hh, map_one] at hz
        simp [hz]
      · exact (action_relWord e i).mpr (fun he => hne (he ▸ hi))
    exact ((action_relWord e e).mp (MonoidHom.mem_ker.mp (hsub he))) rfl
  · intro he
    exact Subgroup.subset_normalClosure (Or.inr ⟨_, ⟨e, he, rfl⟩, rfl⟩)

end CosetConjugacy

namespace CosetConjugacy

def letter (code : ℕ) : Words :=
  let i := code / 2
  let generator : Words :=
    if hi : i < 1 then FreeGroup.of (some ⟨i, hi⟩) else stable
  if code % 2 = 0 then generator else generator⁻¹

def eval (word : List ℕ) : Words := (word.map letter).prod

theorem eval_append (u v : List ℕ) : eval (u ++ v) = eval u * eval v := by
  simp only [eval, List.map_append, List.prod_append]

def repeatBlock (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => w ++ repeatBlock w k

theorem eval_repeat (u : List ℕ) (k : ℕ) : eval (repeatBlock u k) = eval u ^ k := by
  induction k with
  | zero => simp [repeatBlock, eval]
  | succ k ih => rw [repeatBlock, eval_append, ih, pow_succ']

def probe (e : ℕ) : List ℕ :=
  let p := repeatBlock [1,2,0] (2^e)
  let q := repeatBlock [1,3,0] (2^e)
  [2] ++ p ++ [2] ++ q ++ [3] ++ p ++ [3] ++ q

theorem eval_probe (e : ℕ) :
    eval (probe e) = includeCosets (relWord (FreeGroup.of 0) (FreeGroup.of 1) e) := by
  have ha : eval [2] = includeCosets (FreeGroup.of 0) := by
    simp [eval, letter, includeCosets, transversal, stable]
  have hb : eval [1,2,0] = includeCosets (FreeGroup.of 1) := by
    simp [eval, letter, includeCosets, transversal, baseGen, includeBase, stable, mul_assoc]
  have ha' : eval [3] = (eval [2])⁻¹ := by
    simp [eval, letter]
  have hb' : eval [1,3,0] = (eval [1,2,0])⁻¹ := by
    simp [eval, letter, mul_assoc]
  rw [eval_relWord]
  simp only [probe, eval_append, eval_repeat, ha', hb', ha, hb, inv_pow, relWord]
  group

theorem probe_detects (S : Set ℕ) (e : ℕ) :
    QuotientGroup.mk' (N S) (eval (probe e)) = 1 ↔ e ∈ S := by
  rw [eval_probe]
  exact (QuotientGroup.eq_one_iff _).trans (detect S e)

abbrev Inputs := List ℕ × List ℕ
abbrev Algorithms := {f : Inputs → Bool // Computable f}

instance : Countable Algorithms := by
  let f : Algorithms → {g : ℕ → ℕ // Computable g} :=
    fun a => ⟨fun n => Encodable.encode (a.1 (Denumerable.ofNat Inputs n)),
      (Computable.encode.comp a.2).comp (Computable.ofNat Inputs)⟩
  apply Function.Injective.countable (f := f)
  intro a b h
  apply Subtype.ext
  funext x
  have hx := congrArg (fun r : {g : ℕ → ℕ // Computable g} => r.1 (Encodable.encode x)) h
  change Encodable.encode (a.1 (Denumerable.ofNat Inputs (Encodable.encode x))) =
    Encodable.encode (b.1 (Denumerable.ofNat Inputs (Encodable.encode x))) at hx
  rw [Denumerable.ofNat_encode] at hx
  exact Encodable.encode_injective hx

end CosetConjugacy
