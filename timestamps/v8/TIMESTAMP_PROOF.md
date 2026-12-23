# Cryptographic Timestamp Proof — paper_hollenbeck-verbitsky-2010-conjecture (v8)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hollenbeck-verbitsky-2010-conjecture (v8)`
- **Proof Package Generated:** `2026-12-23 04:20:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ffcd616031998259e4695a0a041bd588407b51eac42e66323ba3bd7400cbc79e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:20:47 UTC** (signed by DigiCert, serial `0x2F6198BE0C375E5478DE4B583A269430`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf` | 453,233 | `7d2c2f396649c9486b15a14f26131da3349b711f35aaef50549ecf8e1a9278c1` |
| `Goel_Hollenbeck_Verbitsky_conjecture_false_v8.tex` | 86,754 | `4016417de7eef55e909f38322ca77c0b14080db633498661a50e568bbaaf0841` |
| `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_source.zip` | 27,457 | `5951994645912eb179c59e0ad7b06beea5ce83807b24a6f7d0e0c6339a585d75` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ffcd616031998259e4695a0a041bd588407b51eac42e66323ba3bd7400cbc79e`) at **`2026-12-23 04:20:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf.tsr` certifies `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf` (SHA-256 `7d2c2f396649c9486b15a14f26131da3349b711f35aaef50549ecf8e1a9278c1`) at **`2026-12-23 04:20:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ffcd616031998259e4695a0a041bd588407b51eac42e66323ba3bd7400cbc79e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf.ots` certifies `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf` (SHA-256 `7d2c2f396649c9486b15a14f26131da3349b711f35aaef50549ecf8e1a9278c1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551574
- **GitHub:** https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture/tree/v8
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551574`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture/tree/v8`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf` and `Goel_Hollenbeck_Verbitsky_conjecture_false_v8_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
