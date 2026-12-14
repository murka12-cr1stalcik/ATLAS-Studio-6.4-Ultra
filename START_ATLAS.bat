@echo off
cd /d "%~dp0"
pyw -3 "%~dp0atlas_studio.py"
if errorlevel 1 (echo Не удалось запустить ATLAS. Сначала выполните INSTALL_DEPENDENCIES.bat. & pause)
