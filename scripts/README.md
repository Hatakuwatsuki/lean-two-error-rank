# Verification

[Project scope](../README.md) · [中文导读](../docs/zh.md)

`shared/verify.py` 是本地验证和 CI 模板共用的脚本。默认执行构建、原式测试、算例和公理检查。提供以下两个路径时，还会重新导出证明，分别交给 Nanoda 和 Lean 默认内核复核。任一步失败会返回非零退出码。

## Standard check

Use Python 3.11+ with no third-party packages, Git, and the Lean toolchain in `lean-toolchain`. Run from the root of a fresh checkout. Use `python` in place of `python3` on Windows if needed.

```sh
lake exe cache get
python3 scripts/shared/verify.py
```

The optional [GitHub Actions template](verify.yml) is **inactive**. To enable it, a maintainer with workflow permissions can move it to `.github/workflows/verify.yml`. The template fetches the Mathlib cache for the imported modules and runs the standard check. It does not run the two external replay commands.

## Independent replay

1. Install the pinned project toolchain with elan. Build the [lean4export source](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) using **the project's Lean 4.34.1**. The exporter checkout itself defaults to 4.34.0.
2. Supply a directory containing `nanoda_bin`, `leanchecker` and their runtime libraries from [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). Keep project compilation on 4.34.1.
3. Run the following from the project root in a POSIX shell with elan, adjusting the executable paths for your installation.

```sh
git clone --branch v4.34.0 --depth 1 https://github.com/leanprover/lean4export.git ../lean4export
(cd ../lean4export && lake +leanprover/lean4:v4.34.1 build Export)
elan toolchain install leanprover/lean4:v4.36.0
python3 scripts/shared/verify.py --exporter ../lean4export \
  --checkers "$(dirname "$(elan which --toolchain leanprover/lean4:v4.36.0 lean)")"
```

The equivalent final command on Windows with preinstalled tools is

```powershell
python scripts/shared/verify.py --exporter ..\lean4export --checkers ..\lean-4.36.0-windows\bin
```

The script exports the eight declarations in [Tests/Axioms.lean](../Tests/Axioms.lean) and their transitive dependencies to a temporary NDJSON file. It checks that Nanoda prints all eight declarations and rejects unapproved axioms, then runs `leanchecker --from-export` on the same file. A successful run prints the source and export hashes, the number of declarations checked and both acceptance messages. The temporary files are discarded on exit.

Both checkers share the exported input. Review [the source](../ArithmeticTensor.lean) and [the expanded formula](../Tests/Statement.lean) when assessing the meaning of the statements.

## Reference run

Windows x86-64, using the versions above. Nanoda checked 36,772 declarations with no errors. The Lean default kernel accepted the same export. The hashes identify that run. A rebuild may serialize declarations in a different order.

| SHA-256 | Value |
| --- | --- |
| `ArithmeticTensor.lean` | `8356c4f0e6cc56da9eacbeca0e690b3e493aa2aaa1c43f4a7b93e20b68aa9800` |
| Exported NDJSON | `04b3228e4bdacf7b154ebec4340da3bba4cdcb83c642e051871281f46f180554` |
