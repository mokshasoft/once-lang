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

module MAlonzo.Code.Once.Measure.Copies where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.TypeEquality
import qualified MAlonzo.Code.Once.LinCore.Linearity.CopyFree
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.Measure.Copies._.Body
d_Body_36 a0 a1 a2 = ()
-- Once.Measure.Copies._.Defs
d_Defs_46 a0 a1 = ()
-- Once.Measure.Copies._.Kd
d_Kd_64 a0 = ()
-- Once.Measure.Copies._.LTy
d_LTy_78 a0 = ()
-- Once.Measure.Copies._.Own
d_Own_98 a0 a1 a2 a3 a4 a5 = ()
-- Once.Measure.Copies._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.Measure.Copies.Copies
d_Copies_780 a0 = ()
data T_Copies_780 = C_copies_798 Integer Integer Integer Integer
-- Once.Measure.Copies.Copies.dups
d_dups_790 :: T_Copies_780 -> Integer
d_dups_790 v0
  = case coe v0 of
      C_copies_798 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.Copies.dup-cells
d_dup'45'cells_792 :: T_Copies_780 -> Integer
d_dup'45'cells_792 v0
  = case coe v0 of
      C_copies_798 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.Copies.bcopy-cells
d_bcopy'45'cells_794 :: T_Copies_780 -> Integer
d_bcopy'45'cells_794 v0
  = case coe v0 of
      C_copies_798 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.Copies.clo-cells
d_clo'45'cells_796 :: T_Copies_780 -> Integer
d_clo'45'cells_796 v0
  = case coe v0 of
      C_copies_798 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.none
d_none_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> T_Copies_780
d_none_800 ~v0 = du_none_800
du_none_800 :: T_Copies_780
du_none_800
  = coe
      C_copies_798 (coe (0 :: Integer)) (coe (0 :: Integer))
      (coe (0 :: Integer)) (coe (0 :: Integer))
-- Once.Measure.Copies._⊞_
d__'8862'__802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Copies_780 -> T_Copies_780 -> T_Copies_780
d__'8862'__802 ~v0 v1 v2 = du__'8862'__802 v1 v2
du__'8862'__802 :: T_Copies_780 -> T_Copies_780 -> T_Copies_780
du__'8862'__802 v0 v1
  = case coe v0 of
      C_copies_798 v2 v3 v4 v5
        -> case coe v1 of
             C_copies_798 v6 v7 v8 v9
               -> coe
                    C_copies_798 (coe addInt (coe v2) (coe v6))
                    (coe addInt (coe v3) (coe v7)) (coe addInt (coe v4) (coe v8))
                    (coe addInt (coe v5) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.bump
d_bump_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer
d_bump_820 ~v0 v1 v2 = du_bump_820 v1 v2
du_bump_820 :: Bool -> Integer -> Integer
du_bump_820 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
      (coe addInt (coe (1 :: Integer)) (coe v1)) (coe v1)
-- Once.Measure.Copies.tm
d_tm_834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Copies_780
d_tm_834 ~v0 ~v1 v2 v3 v4 v5 = du_tm_834 v2 v3 v4 v5
du_tm_834 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_Copies_780
du_tm_834 v0 v1 v2 v3
  = let v4 = coe du_none_800 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                du__'8862'__802 (coe du_tm_834 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_tm_834 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              du__'8862'__802
                              (coe du_tm_834 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_tm_834 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> coe
                       C_copies_798 (coe (1 :: Integer))
                       (coe
                          du_bump_820
                          (coe
                             MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774 (coe v1))
                          (coe (0 :: Integer)))
                       (coe (0 :: Integer)) (coe (0 :: Integer))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       du__'8862'__802
                       (coe du_tm_834 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_tm_834 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v5 v7 v10 v11 v12
           -> coe
                du_tm_834
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v7)
                   (coe v11))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v5)
                      (coe v11))
                   (coe v2))
                (coe v2) (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_tm_834
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_tm_834 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_tm_834 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_tm_834 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       du__'8862'__802
                       (coe du_tm_834 (coe v11) (coe v1) (coe v2) (coe v9))
                       (coe du_tm_834 (coe v12) (coe v1) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                  -> coe
                       du_tm_834
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
           -> coe
                C_copies_798 (coe (0 :: Integer)) (coe (0 :: Integer))
                (coe
                   du_bump_820
                   (coe
                      MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774 (coe v0))
                   (coe (0 :: Integer)))
                (coe (0 :: Integer))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_tm_834 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe v14))
                       (coe v15) (coe v10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe du_tm_834 (coe v1) (coe v14) (coe v15) (coe v10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du__'8862'__802
                       (coe
                          C_copies_798 (coe (0 :: Integer)) (coe (0 :: Integer))
                          (coe (0 :: Integer))
                          (coe
                             du_bump_820
                             (coe
                                MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774 (coe v1))
                             (coe (0 :: Integer))))
                       (coe
                          du_tm_834 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                             (coe v14))
                          (coe v15) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9
           -> coe
                du_tm_834 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v8)
         _ -> coe v4)
-- Once.Measure.Copies.body
d_body_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 -> T_Copies_780
d_body_886 ~v0 ~v1 v2 v3 = du_body_886 v2 v3
du_body_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 -> T_Copies_780
du_body_886 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe
                    du_tm_834 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v10)
                       (coe v11))
                    (coe v12) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe du_tm_834 (coe v10) (coe v11) (coe v12) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.defs
d_defs_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 -> T_Copies_780
d_defs_894 ~v0 v1 v2 = du_defs_894 v1 v2
du_defs_894 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 -> T_Copies_780
du_defs_894 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572 -> coe du_none_800
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v6 v7
               -> coe
                    du__'8862'__802 (coe du_defs_894 (coe v6) (coe v4))
                    (coe du_body_886 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.showT
d_showT_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showT_900 ~v0 v1 = du_showT_900 v1
du_showT_900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showT_900 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe ("1" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe ("0" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("(" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showT_900 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("*" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showT_900 (coe v2)) (")" :: Data.Text.Text))))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("(" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showT_900 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("+" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showT_900 (coe v2)) (")" :: Data.Text.Text))))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("C" :: Data.Text.Text) (coe du_showT_900 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe ("Fn" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe ("Nu" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe ("Mu" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe ("w" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.headOf
d_headOf_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_headOf_920 ~v0 ~v1 ~v2 v3 v4 v5 = du_headOf_920 v3 v4 v5
du_headOf_920 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_headOf_920 v0 v1 v2
  = let v3 = "_" :: Data.Text.Text in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe ("id" :: Data.Text.Text)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_headOf_920 (coe v5) (coe v1) (coe v8))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("." :: Data.Text.Text)
                   (coe du_headOf_920 (coe v0) (coe v5) (coe v9)))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                              ("<" :: Data.Text.Text)
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 (coe du_headOf_920 (coe v11) (coe v13) (coe v9))
                                 (coe
                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                    ("|" :: Data.Text.Text)
                                    (coe
                                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                       (coe du_headOf_920 (coe v12) (coe v14) (coe v10))
                                       (">" :: Data.Text.Text))))
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> coe ("a" :: Data.Text.Text)
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v11 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v13 v14
                         -> coe ("app" :: Data.Text.Text)
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> case coe v7 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v9 v10 v11 v12
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v13
                                -> coe ("unf" :: Data.Text.Text)
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         _ -> coe v3)
-- Once.Measure.Copies.sitesT
d_sitesT_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_sitesT_938 ~v0 ~v1 v2 v3 v4 v5 = du_sitesT_938 v2 v3 v4 v5
du_sitesT_938 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_sitesT_938 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_sitesT_938 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_sitesT_938 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe du_sitesT_938 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_sitesT_938 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_sitesT_938 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_sitesT_938 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v5 v7 v10 v11 v12
           -> coe
                du_sitesT_938
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v7)
                   (coe v11))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v5)
                      (coe v11))
                   (coe v2))
                (coe v2) (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_sitesT_938
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_sitesT_938 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_sitesT_938 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_sitesT_938 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_sitesT_938 (coe v11) (coe v1) (coe v2) (coe v9))
                       (coe du_sitesT_938 (coe v12) (coe v1) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                  -> coe
                       du_sitesT_938
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_sitesT_938 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe v14))
                       (coe v15) (coe v10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe du_sitesT_938 (coe v1) (coe v14) (coe v15) (coe v10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe
                             MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774 (coe v1))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (coe du_showT_900 (coe v1))
                                (coe
                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                   (":" :: Data.Text.Text)
                                   (coe
                                      du_headOf_920
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe v1) (coe v14))
                                      (coe v15) (coe v10))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe
                          du_sitesT_938 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                             (coe v14))
                          (coe v15) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9
           -> coe
                du_sitesT_938 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v8)
         _ -> coe v4)
-- Once.Measure.Copies.sitesB
d_sitesB_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_sitesB_986 ~v0 ~v1 v2 v3 = du_sitesB_986 v2 v3
du_sitesB_986 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_sitesB_986 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe
                    du_sitesT_938 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v10)
                       (coe v11))
                    (coe v12) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe du_sitesT_938 (coe v10) (coe v11) (coe v12) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.clo-sites
d_clo'45'sites_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_clo'45'sites_994 ~v0 v1 v2 = du_clo'45'sites_994 v1 v2
du_clo'45'sites_994 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_clo'45'sites_994 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe du_clo'45'sites_994 (coe v6) (coe v4))
                    (coe du_sitesB_986 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.show-sites
d_show'45'sites_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_show'45'sites_1000 ~v0 v1 = du_show'45'sites_1000 v1
du_show'45'sites_1000 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_show'45'sites_1000 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("clo-sites:" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 v2 ->
               coe
                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                 (" " :: Data.Text.Text)
                 (coe MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1 v2)))
         (coe ("" :: Data.Text.Text)) (coe v0))
-- Once.Measure.Copies.Fact
d_Fact_1008 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Fact_1008 = erased
-- Once.Measure.Copies.under?
d_under'63'_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_under'63'_1010 ~v0 v1 = du_under'63'_1010 v1
du_under'63'_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_under'63'_1010 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v1 ->
            case coe v1 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
                -> case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4 -> coe v1
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0)) (coe v3)
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Once.Measure.Copies.facts
d_facts_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_facts_1030 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                   (coe v11))
                (coe
                   d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                   (coe v12))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                         -> coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v14) (coe v16)
                                 (coe v12))
                              (coe
                                 d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                                 (coe v13))
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4)
                          (coe v11))
                       (coe
                          d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
           -> coe
                d_facts_1030 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v7) (coe v9)
                   (coe v13))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v7)
                      (coe v13))
                   (coe v4))
                (coe v4) (coe v14)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v11
           -> case coe v3 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v4 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              d_facts_1030 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v12))
                              (coe v13) (coe v15) (coe v11)
                       _ -> coe v6
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
           -> coe
                d_facts_1030 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v10)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> coe
                       d_facts_1030 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4)
                       (coe v11)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> coe
                       d_facts_1030 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4)
                       (coe v11)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_facts_1030 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4)
                          (coe v11))
                       (coe
                          d_facts_1030 (coe v0) (coe v1) (coe v14) (coe v3) (coe v4)
                          (coe v12))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
                  -> coe
                       d_facts_1030 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v11)
                          (coe v2))
                       (coe v3) (coe v4) (coe v10)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v12 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
                  -> coe
                       d_facts_1030 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v12)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v12 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_under'63'_1010
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v15)
                             (coe v16) (coe v17))
                          (d_facts_1030
                             (coe v0) (coe v1) (coe v3) (coe v16) (coe v17) (coe v12)))
                       (coe
                          d_factsO_1042 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                          (coe v12)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownOf_2424 (coe v0)
                             (coe v1) (coe v3) (coe v16) (coe v17) (coe v12)))
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v10 v11 v12 v13
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v11)
                             (coe v3) (coe v4)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
                  -> coe
                       d_facts_1030 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v12)
                _ -> coe v6
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
           -> coe
                d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v10)
         _ -> coe v6)
-- Once.Measure.Copies.factsO
d_factsO_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsO_1042 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'bg_2100
        -> coe
             d_facts_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2108
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fst_2120 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v19
                      -> coe
                           d_factsO_1042 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4)
                           (coe v19) (coe v12)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'snd_2132 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v19
                      -> coe
                           d_factsO_1042 (coe v0) (coe v1) (coe v14) (coe v3) (coe v4)
                           (coe v19) (coe v12)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'split_2148 v14 v15
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
                      -> case coe v22 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v28
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v33
                                    -> coe
                                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                         (coe
                                            d_factsO_1042 (coe v0) (coe v1) (coe v16) (coe v19)
                                            (coe v4) (coe v28) (coe v14))
                                         (coe
                                            d_factsO_1042 (coe v0) (coe v1) (coe v17) (coe v3)
                                            (coe v19) (coe v33) (coe v15))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'case_2162 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v21 v22
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              d_factsO_1042 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                              (coe v21) (coe v13))
                           (coe
                              d_factsO_1042 (coe v0) (coe v1) (coe v2) (coe v16) (coe v4)
                              (coe v22) (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fork_2184 v17 v18
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v21 v22
                      -> case coe v5 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v24 v27 v28
                             -> case coe v24 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v29 v30
                                    -> case coe v27 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v36 v37
                                           -> case coe v36 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v42
                                                  -> case coe v37 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v47
                                                         -> coe
                                                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                              (coe
                                                                 d_factsO_1042 (coe v0) (coe v1)
                                                                 (coe v19) (coe v29) (coe v21)
                                                                 (coe v42) (coe v17))
                                                              (coe
                                                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                                 (coe
                                                                    d_factsO_1042 (coe v0) (coe v1)
                                                                    (coe v20) (coe v30) (coe v22)
                                                                    (coe v47) (coe v18))
                                                                 (coe
                                                                    d_facts_1030 (coe v0) (coe v1)
                                                                    (coe v2) (coe v3) (coe v24)
                                                                    (coe v28)))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2198 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v15 v18 v19
               -> case coe v18 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v23
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              d_facts_1030 (coe v0) (coe v1)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v15)
                              (coe v4) (coe v23))
                           (coe
                              d_factsO_1042 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15)
                              (coe v19) (coe v13))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2212 v13
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v15 v18 v19
               -> case coe v19 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v23
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              d_factsO_1042 (coe v0) (coe v1) (coe v2) (coe v15) (coe v4)
                              (coe v18) (coe v13))
                           (coe
                              d_facts_1030 (coe v0) (coe v1)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                              (coe v15) (coe v23))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.factsB
d_factsB_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsB_1148 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v10 v11 v12 v13 v14
               -> coe
                    d_facts_1030 (coe v0) (coe v1)
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v12)
                       (coe v13))
                    (coe v14) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v10 v11 v12 v13 v14
               -> coe
                    d_facts_1030 (coe v0) (coe v1) (coe v12) (coe v13) (coe v14)
                    (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.factsD
d_factsD_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsD_1156 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe d_factsD_1156 (coe v0) (coe v7) (coe v5))
                    (coe d_factsB_1148 (coe v0) (coe v7) (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.elemT
d_elemT_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
d_elemT_1162 ~v0 v1 = du_elemT_1162 v1
du_elemT_1162 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
du_elemT_1162 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 ->
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
              (coe
                 MAlonzo.Code.Once.LinCore.Core.TypeEquality.du_eqT_1156 (coe v0)
                 (coe v1))))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
-- Once.Measure.Copies.stepL
d_stepL_1170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_stepL_1170 ~v0 v1 v2 = du_stepL_1170 v1 v2
du_stepL_1170 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_stepL_1170 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            case coe v2 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                -> case coe v4 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                       -> coe
                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                            (coe
                               MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe du_elemT_1162 v6 v1)
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_elemT_1162 v5 v3)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v3))
                            (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                            (coe du_elemT_1162 v5 v3) (coe v3)
                            (coe
                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe v1) (coe v0)
-- Once.Measure.Copies.iter
d_iter_1188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_iter_1188 ~v0 v1 v2 v3 = du_iter_1188 v1 v2 v3
du_iter_1188 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_iter_1188 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                du_iter_1188 (coe v3) (coe v1)
                (coe du_stepL_1170 (coe v1) (coe v2)))
-- Once.Measure.Copies.closT
d_closT_1208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_closT_1208 ~v0 ~v1 v2 v3 v4 v5 = du_closT_1208 v2 v3 v4 v5
du_closT_1208 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_closT_1208 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_closT_1208 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_closT_1208 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe du_closT_1208 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_closT_1208 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_closT_1208 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_closT_1208 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v5 v7 v10 v11 v12
           -> coe
                du_closT_1208
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v5) (coe v7)
                   (coe v11))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v5)
                      (coe v11))
                   (coe v2))
                (coe v2) (coe v12)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_closT_1208
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_closT_1208 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_closT_1208 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_closT_1208 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_closT_1208 (coe v11) (coe v1) (coe v2) (coe v9))
                       (coe du_closT_1208 (coe v12) (coe v1) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                  -> coe
                       du_closT_1208
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       du_closT_1208 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe v14))
                       (coe v15) (coe v10)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v13)
                             (coe v14) (coe v15))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                       (coe du_closT_1208 (coe v1) (coe v14) (coe v15) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v10 v11
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v12 v13 v14 v15
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v13)
                             (coe v14) (coe v15))
                          (coe
                             MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_774
                             (coe v1)))
                       (coe
                          du_closT_1208 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                             (coe v14))
                          (coe v15) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9
           -> coe
                du_closT_1208 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v8)
         _ -> coe v4)
-- Once.Measure.Copies.closD
d_closD_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_closD_1268 ~v0 v1 v2 = du_closD_1268 v1 v2
du_closD_1268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_closD_1268 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v6 v7
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v12 v13
                      -> case coe v7 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v14 v15 v16 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe du_closD_1268 (coe v6) (coe v4))
                                  (coe
                                     du_closT_1208
                                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                        (coe v16) (coe v17))
                                     (coe v18) (coe v12))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v12 v13
                      -> case coe v7 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v14 v15 v16 v17 v18
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe du_closD_1268 (coe v6) (coe v4))
                                  (coe du_closT_1208 (coe v16) (coe v17) (coe v18) (coe v12))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.Copies.count
d_count_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> (AgdaAny -> Bool) -> [AgdaAny] -> Integer
d_count_1280 ~v0 ~v1 v2 = du_count_1280 v2
du_count_1280 :: (AgdaAny -> Bool) -> [AgdaAny] -> Integer
du_count_1280 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v1 v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0 v1)
              (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v2)))
      (coe (0 :: Integer))
-- Once.Measure.Copies.lent-reach
d_lent'45'reach_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_lent'45'reach_1290 v0 v1 v2
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("lent-entries: total=" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            MAlonzo.Code.Data.Nat.Show.d_show_56
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (coe du_cs_1302 (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" pruned=" :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  MAlonzo.Code.Data.Nat.Show.d_show_56
                  (coe
                     du_count_1280
                     (\ v3 ->
                        MAlonzo.Code.Data.Bool.Base.d_not_22
                          (coe
                             du_elemT_1162 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                             (d_l_1300 (coe v0) (coe v1) (coe v2))))
                     (coe du_cs_1302 (coe v1) (coe v2))))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (" copying=" :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        MAlonzo.Code.Data.Nat.Show.d_show_56
                        (coe
                           du_count_1280
                           (\ v3 -> MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                           (coe du_cs_1302 (coe v1) (coe v2))))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (" copying-pruned=" :: Data.Text.Text)
                        (coe
                           MAlonzo.Code.Data.Nat.Show.d_show_56
                           (coe
                              du_count_1280
                              (\ v3 ->
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.d_not_22
                                      (coe
                                         du_elemT_1162
                                         (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                                         (d_l_1300 (coe v0) (coe v1) (coe v2)))))
                              (coe du_cs_1302 (coe v1) (coe v2))))))))))
-- Once.Measure.Copies._.fs
d_fs_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_fs_1298 v0 v1 v2 = coe d_factsD_1156 (coe v0) (coe v1) (coe v2)
-- Once.Measure.Copies._.l
d_l_1300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_l_1300 v0 v1 v2
  = coe
      du_iter_1188
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (d_fs_1298 (coe v0) (coe v1) (coe v2))))
      (coe d_fs_1298 (coe v0) (coe v1) (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.Measure.Copies._.cs
d_cs_1302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cs_1302 ~v0 v1 v2 = du_cs_1302 v1 v2
du_cs_1302 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_cs_1302 v0 v1 = coe du_closD_1268 (coe v0) (coe v1)
-- Once.Measure.Copies.show-copies
d_show'45'copies_1308 ::
  T_Copies_780 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_show'45'copies_1308 v0
  = case coe v0 of
      C_copies_798 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("copies: dups=" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" dup-cells=" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" bcopy-cells=" :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" clo-cells=" :: Data.Text.Text)
                               (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v4)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
