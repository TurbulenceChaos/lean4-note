#!/bin/bash

set -e -o pipefail # stop if a command or pipeline fails

lake exe cache get
lake build
lake build :literateHtml
