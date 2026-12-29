import PolygonHomology.Block
import PolygonHomology.Growth

namespace Polygon.Block
theorem independent (rh : Bool) (m : Nat) (bound : m ≤ perimeter rh)
    (h : m &&& neighbors rh m = 0) :
    size m ≤ size (neighbors rh m) ∧
    (size m = size (neighbors rh m) → m ≠ 0 →
      rh = true ∧ m = 3591 ∧ neighbors rh m = 504) := by
  have hm := finite_check rh m bound
  simp [ok, h] at hm
  exact ⟨hm.1.1, fun he hn => by simpa [he,hn,and_assoc] using hm.1.2⟩

theorem local_cut (rh : Bool) (m : Nat) (bound : m ≤ perimeter rh)
    (nonempty : m ≠ 0) (proper : m ≠ perimeter rh) :
    4 ≤ cut rh m ∧ cut rh m % 2 = 0 ∧
    (splits m = 0 → 12 ≤ cut rh m) ∧
    (splits m = 1 → cut rh m = 4 → size m = 1 ∨ size (perimeter rh) = size m + 1) := by
  have hm := finite_check rh m bound
  simp [ok, nonempty, proper] at hm
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hm.2
  exact ⟨h₁,h₂,fun ht => by simpa [ht] using h₃,
    fun ht hw => by simpa [ht,hw] using h₄⟩

def expand (rh : Bool) (s : Nat) := s ||| neighbors rh s
def ball (rh : Bool) (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => expand rh (ball rh s n)

def vertexOK (rh : Bool) (i : Nat) : Bool :=
  cut rh (2^i) == 4 && ball rh (2^i) (if rh then 4 else 3) == perimeter rh

theorem degree_and_diameter (rh : Bool) (i : Nat) (hi : i < (if rh then 12 else 9)) :
    cut rh (2^i) = 4 ∧ ball rh (2^i) (if rh then 4 else 3) = perimeter rh := by
  have ht : check (vertexOK false) 0 3 = true := by decide +kernel
  have ht' : vertexOK false 8 = true := by decide +kernel
  have hr : check (vertexOK true) 0 3 = true := by decide +kernel
  have hr' : check (vertexOK true) 8 2 = true := by decide +kernel
  have h : vertexOK rh i = true := by
    cases rh
    · by_cases h : i < 8
      · exact check_sound ht _ (by omega) h
      · simp at hi
        exact (show i=8 from by omega).symm ▸ ht'
    · by_cases h : i < 8
      · exact check_sound hr _ (by omega) h
      · simp at hi
        exact check_sound hr' _ (by omega) hi
  simpa only [vertexOK, Bool.and_eq_true, beq_iff_eq] using h

end Polygon.Block
