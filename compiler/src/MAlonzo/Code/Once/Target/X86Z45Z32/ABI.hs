{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Target.X86Z45Z32.ABI where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Once.Spec.ABI
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg

-- Once.Target.X86-32.ABI.fastcall-i386
d_fastcall'45'i386_8 :: MAlonzo.Code.Once.Spec.ABI.T_Convention_36
d_fastcall'45'i386_8
  = coe
      MAlonzo.Code.Once.Spec.ABI.C_constructor_74 (coe (4 :: Integer))
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esp_24)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ebx_12)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_esi_18)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edi_20)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ebp_22)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
      (coe (64 :: Integer)) (coe (4 :: Integer))
