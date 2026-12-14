@echo off
setlocal
chcp 65001 >nul
title Build ATLAS Studio 6.4 Ultra
cd /d "%~dp0"

set "PY_CMD=py -3"
%PY_CMD% -c "import sys; assert sys.version_info >= (3,10)" >nul 2>nul
if errorlevel 1 (
  echo [ERROR] Python 3.10 or newer with Python Launcher is required.
  pause
  exit /b 1
)

%PY_CMD% -c "import PySide6, PyInstaller" >nul 2>nul
if errorlevel 1 (
  echo [ERROR] PySide6 and PyInstaller must be installed in this Python environment.
  echo First run INSTALL_DEPENDENCIES.bat, then install PyInstaller for this Python.
  pause
  exit /b 1
)

%PY_CMD% -m py_compile atlas_studio.py
if errorlevel 1 (
  echo [ERROR] Python syntax check failed.
  pause
  exit /b 1
)

%PY_CMD% -m PyInstaller --noconfirm --clean --onefile --windowed --name ATLAS --collect-all PySide6 atlas_studio.py
if errorlevel 1 (
  echo [ERROR] PyInstaller build failed. See the log above.
  pause
  exit /b 1
)

if not exist "dist\ATLAS.exe" (
  echo [ERROR] Build finished but dist\ATLAS.exe was not found.
  pause
  exit /b 1
)
copy /Y "dist\ATLAS.exe" "ATLAS.exe" >nul
if errorlevel 1 (
  echo [ERROR] Could not copy ATLAS.exe next to the source files.
  pause
  exit /b 1
)
echo [OK] ATLAS.exe created next to this script.
pause
exit /b 0
