import OSGFull.RefRankInteger
namespace OSG.RefRank
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000

def centers1 : Fin 1 → XYZ ℤ := ![![0,0,0]]
def cloud1 : Fin 3 → XYZ ℤ := ![![0,0,1],![1,0,2],![0,1,3]]

def left1 (i : Col 1) (j : Row 3) : ℤ :=
  let table : Fin 1 → Fin 2 → Fin 3 → Fin 3 → Fin 3 → ℤ :=
    ![![![![![26,4,0],![-8,-28,0],![-63,27,0]],![![-1,26,0],![16,-12,0],![-27,-54,0]],![![7,-12,0],![-112,84,0],![189,-81,0]]],![![![1,-9,0],![-16,12,0],![27,54,0]],![![9,4,0],![-8,-28,0],![-63,27,0]],![![1,8,0],![-16,-56,0],![27,54,0]]]]]
  table i.1 i.2.1 i.2.2 j.1 j.2

theorem depths1 : depthsOK centers1 cloud1 = true := by decide +kernel

theorem cert1 : checks centers1 cloud1 left1 220320000 = true := by decide +kernel

end OSG.RefRank
