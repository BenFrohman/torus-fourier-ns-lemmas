# Official CI kernel certificate: run 47162089391 on commit e36a64da

`kernel-certificate-run47162089391.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15754416875) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/torus-fourier-ns-lemmas/actions/runs/47162089391 (conclusion: success)
- Commit: e36a64da4411b381a519e0780c6adf3ce08c2a17 (main, "Merge pull request #7 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 11:24 CT (17:24 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: 7f5ebc72567e08886ca90bc0e3d07821a782fe11e46163dda5fd4872eec0184d

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at e36a64da are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8279 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 250 theorems in 14 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 15 of 15 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937048203) are unchanged and kept as history.
