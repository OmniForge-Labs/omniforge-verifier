# `omniforge-verifier` — Open-Source Zero-Trust Certificate Verifier (MIT)

Auditable, zero-dependency, standalone Rust verifier for OmniForge compliance and model-counting certificates. Blastwall scan certificates use the `omniforge_mhs_cert_v1` format. The verifier checks three formats:
- `omniforge_ddnnf_v1`: independently verifies DAG acyclicity, `And` decomposability (disjoint variable supports), `Decision` syntactic determinism, exact model count, and exhaustive/sampled semantic equivalence directly against the original DIMACS CNF.
- `omniforge_sumcheck_fs_v1`: independently verifies Fiat-Shamir LFKN Sum-Check `#SAT` transcripts over $\mathbb{F}_{2^{61}-1}$ (SHA-256 CNF binding, round sum-checks $s_i(0)+s_i(1)=c_i$, Fiat-Shamir challenge derivation, and final oracle check).
- `omniforge_mhs_cert_v1`: independently verifies SHA-256 hypergraph binding (`input_sha256`), certificate structure, and exhaustive MHS hitting/inclusion-minimality witnesses.

Zero external crates. Build and audit in 2 seconds:
```bash
cargo build --release
./target/release/omniforge-verifier <cert.json> <orig.cnf|orig.hgr>
```
