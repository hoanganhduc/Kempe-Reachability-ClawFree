import KempeClawFreeProofs.Protected.DirectPathModel

namespace KempeClawFreeProofs.Protected.DirectPaths.Cert

/-- One constant-size bare-gate path, checked in both directions. -/
theorem checked_and101_111 (rev : Bool) : Certificate .and101_111 rev := by
  cases rev <;> constructor <;> decide

end KempeClawFreeProofs.Protected.DirectPaths.Cert
