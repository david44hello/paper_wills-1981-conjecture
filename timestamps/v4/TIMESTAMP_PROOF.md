# Cryptographic Timestamp Proof — paper_wills-1981-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_wills-1981-conjecture (v4)`
- **Proof Package Generated:** `2026-12-26 18:25:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b2800cd56b0a8a2932ce323c00c425c336f43d673ebc9a245bfa89b96ff89818`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 18:25:40 UTC** (signed by DigiCert, serial `0xA7A5721B7DBFE92DA4FEC16AED707FFA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 18:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `wills_1981_conjecture_v4.pdf` | 501,172 | `d2649245f4f6fef35d85bd861e4473c1a37a68cdc33892fd3e667c7111b2ea0c` |
| `wills_1981_conjecture_v4.tex` | 49,586 | `236529d8e2faa313c0df978c0e6ed8461e3124dd80dd2c165824e595f9dc4547` |
| `wills_1981_conjecture_v4_source.zip` | 18,638 | `99d5df870f1d8465eaa8cd895cfac7b9f1dbf944942de11c01b4f699ba252048` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b2800cd56b0a8a2932ce323c00c425c336f43d673ebc9a245bfa89b96ff89818`) at **`2026-12-26 18:25:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `wills_1981_conjecture_v4.pdf.tsr` certifies `wills_1981_conjecture_v4.pdf` (SHA-256 `d2649245f4f6fef35d85bd861e4473c1a37a68cdc33892fd3e667c7111b2ea0c`) at **`2026-12-26 18:25:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b2800cd56b0a8a2932ce323c00c425c336f43d673ebc9a245bfa89b96ff89818`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `wills_1981_conjecture_v4.pdf.ots` certifies `wills_1981_conjecture_v4.pdf` (SHA-256 `d2649245f4f6fef35d85bd861e4473c1a37a68cdc33892fd3e667c7111b2ea0c`) — **Pending Bitcoin confirmation — submitted 2026-12-26 18:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25663222
- **GitHub:** https://github.com/david44hello/paper_wills-1981-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25663222`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_wills-1981-conjecture/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_wills-1981-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_wills-1981-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `wills_1981_conjecture_v4.pdf` and `wills_1981_conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
